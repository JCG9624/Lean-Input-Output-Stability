import Disturbance

/-! From the matrix pencil to the disturbed storage inequality and robust gain. -/
noncomputable section
namespace DiscreteIQC.Converse.LMI
open OZF Matrix Finset
set_option maxHeartbeats 2200000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (G : Plant E) (e : State E n ≃ₗ[ℝ] (ι → ℝ))
  {X : Matrix ι ι ℝ} {P : Block (n+1)}

def valueX (X : Matrix ι ι ℝ) : QuadraticForm ℝ (State E n) :=
  X.toQuadraticForm'.comp e.toLinearMap

def balance (X : Matrix ι ι ℝ) (P : Block (n+1)) (z : Data E n) :=
  valueX e X (afterStep G z) - valueX e X z.1 + P.toQuadraticForm' (read G z)

theorem nominal (hl : (slack G e X P).PosDef) (z : Data E n) (ne : z ≠ 0)
    (hz : z.2.2^2 = 0) : balance G e X P z < 0 := by
  obtain ⟨s,u,w⟩ := z
  change w^2 = 0 at hz
  have hw := sq_eq_zero_iff.mp hz
  subst w
  let v : Joint ι → ℝ := Sum.elim (e s) (fun _ => u)
  have h0 : past v = e s := rfl
  have h1 : input v = u := rfl
  have h2 : now e v = s := by rw [now,h0,e.symm_apply_apply]
  have hn : v ≠ 0 := by
    intro eq
    rw [eq,map_zero] at h0 h1
    have a : s = 0 := e.injective (by rw [map_zero,h0])
    exact ne (by rw [a,← h1];rfl)
  have h := hl.dotProduct_mulVec_pos hn
  rw [star_trivial,slack,Matrix.sub_mulVec,Matrix.sub_mulVec,dotProduct_sub,dotProduct_sub,
    pull_eval,pull_eval,pull_eval] at h
  have fx : xMap G e v = xx G (s,u,0) := by
    change windowX G e v = _
    simp only [windowX,xx,h2,h1,add_zero]
  have fy : yMap e v = yy (s,u,0) := by
    change windowY e v = _
    simp only [windowY,yy,h2,h1]
  have fd : forward G e v = e (afterStep G (s,u,0)) := by
    change e (nextState G (now e v).1 (input v),Fin.tail (xMap G e v),Fin.tail (yMap e v)) = _
    rw [fx,fy,h2,h1];rfl
  have rd : readout G e v = read G (s,u,0) := by
    change Sum.elim (xMap G e v) (yMap e v) = _
    rw [fx,fy];rfl
  rw [fd,rd,h0] at h
  simp only [balance,valueX,QuadraticMap.comp_apply,LinearEquiv.coe_coe,evalQ]
  linarith only [h]

variable [FiniteDimensional ℝ E]
theorem storage_of_lmi (hx : X.PosSemidef) (hl : (slack G e X P).PosDef) :
    Storage G P := by
  have cv : Continuous (valueX e X) := (contQ X).comp e.toLinearMap.continuous_of_finiteDimensional
  have cf : Continuous (balance G e X P) :=
    ((cv.comp (cont_step G)).sub (cv.comp continuous_fst)).add ((contQ P).comp (cont_read G))
  have ct : Continuous (size (E:=E) (n:=n)) := by unfold size sq; fun_prop
  have nt (z : Data E n) : 0 ≤ size z := by unfold size sq; positivity
  have sf (a : ℝ) (z : Data E n) : balance G e X P (a • z) = a^2 * balance G e X P z := by
    simp only [balance,step_scale,read_scale,Prod.smul_fst,QuadraticMap.map_smul,smul_eq_mul]
    ring
  obtain ⟨ε,H,hε,hH,step⟩ := uniform_supply _ _ (fun z : Data E n => z.2.2^2)
    cf ct (by fun_prop) nt (fun _ => sq_nonneg _) sf size_scale
    (fun a z => by simp [mul_pow]) (nominal G e hl)
  refine ⟨valueX e X,?_,ε,H,hε,hH,?_⟩
  · intro s
    simp only [valueX,QuadraticMap.comp_apply,LinearEquiv.coe_coe,evalQ]
    simpa only [star_trivial] using hx.dotProduct_mulVec_nonneg (e s)
  · intro p x y u w
    have h := step ((p,x,y),u,w)
    rw [balance,evalQ] at h
    exact h

theorem andrey_sufficiency (hs : Pᵀ = P) (hc : Certificate P)
    (hx : X.PosSemidef) (hl : (slack G e X P).PosDef) : Robust G :=
  sufficient ⟨n,P,hs,hc,storage_of_lmi G e hx hl⟩

end DiscreteIQC.Converse.LMI
