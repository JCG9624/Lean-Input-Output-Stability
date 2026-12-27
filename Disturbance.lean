import UniformSupply

noncomputable section
namespace DiscreteIQC.Converse.LMI
open OZF Matrix Finset
set_option maxHeartbeats 2000000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem evalQ (X : Matrix ι ι ℝ) (v : ι → ℝ) :
    X.toQuadraticForm' v = v ⬝ᵥ (X *ᵥ v) := by
  rw [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,toLinearMap₂'_apply']

theorem contQ (X : Matrix ι ι ℝ) : Continuous X.toQuadraticForm' := by
  change Continuous (fun z => X.toQuadraticForm' z)
  simp only [evalQ,dotProduct,mulVec]
  fun_prop

abbrev Data (E : Type) (n : ℕ) := State E n × ℝ × ℝ
variable (G : Plant E)
def xx (z : Data E n) := append z.1.2.1 (out G z.1.1 z.2.1 + z.2.2)
def yy (z : Data E n) := append z.1.2.2 z.2.1
def afterStep (z : Data E n) : State E n :=
  (nextState G z.1.1 z.2.1,Fin.tail (xx G z),Fin.tail (yy z))
def read (z : Data E n) := Sum.elim (xx G z) (yy z)
def size (z : Data E n) := ‖z.1.1‖^2 + sq z.1.2.1 + sq z.1.2.2 + z.2.1^2

theorem size_scale (a : ℝ) (z : Data E n) : size (a • z) = a^2 * size z := by
  simp only [size,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    sq,Pi.smul_apply,smul_eq_mul,← mul_sum]
  ring

theorem xx_scale (a : ℝ) (z : Data E n) : xx G (a • z) = a • xx G z := by
  simp only [xx,out,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul]
  rw [mul_left_comm G.b,← mul_sub,← mul_add,append_smul]

theorem yy_scale (a : ℝ) (z : Data E n) : yy (a • z) = a • yy z :=
  append_smul _ _ _

theorem step_scale (a : ℝ) (z : Data E n) :
    afterStep G (a • z) = a • afterStep G z := by
  simp only [afterStep,xx_scale,yy_scale,Prod.smul_fst,Prod.smul_snd,nextState,
    map_smul,smul_eq_mul,mul_smul,Prod.smul_mk,smul_add]
  rfl

theorem read_scale (a : ℝ) (z : Data E n) : read G (a • z) = a • read G z := by
  funext i
  cases i <;> simp [read,xx_scale,yy_scale]

variable [FiniteDimensional ℝ E]

theorem cont_xx : Continuous (xx G (n:=n)) := by
  have hc := G.C.continuous_of_finiteDimensional
  apply continuous_pi
  intro i
  cases i using Fin.lastCases <;> simp [xx,append,out] <;> fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cont_yy : Continuous (yy (E:=E) (n:=n)) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases <;> simp [yy,append] <;> fun_prop

theorem cont_step : Continuous (afterStep G (n:=n)) := by
  have ha := G.A.continuous_of_finiteDimensional
  apply Continuous.prodMk
  · unfold nextState
    fun_prop
  apply Continuous.prodMk
  · exact continuous_pi fun i => (continuous_apply i.succ).comp (cont_xx G)
  · exact continuous_pi fun i => (continuous_apply i.succ).comp cont_yy

theorem cont_read : Continuous (read G (n:=n)) := by
  apply continuous_pi
  intro i
  cases i with
  | inl j => exact (continuous_apply j).comp (cont_xx G)
  | inr j => exact (continuous_apply j).comp cont_yy

end DiscreteIQC.Converse.LMI
