import CertificateSearch
namespace FiniteCOP.Demo
open DiscreteIQC DiscreteIQC.IO DiscreteIQC.IO.Recovery Peak
/-- Signed H=q, i.e. G=-q in the paper. -/
def delayData (k : ℚ) : Data := ⟨[1],[0,-1],k⟩
noncomputable def H : Sig := fun j => if j=1 then 1 else 0
theorem model (k : ℚ) (hk : 0 < k) : Model (delayData k) H := by
  have a : realSeq (delayData k).left = impulse := by
    ext j
    cases j <;> simp [realSeq,Data.left,delayData,coeff,impulse]
  have b : realSeq (delayData k).right = H := by
    ext j
    match j with
    | 0 => simp [realSeq,Data.right,delayData,coeff,H]
    | 1 => simp [realSeq,Data.right,delayData,coeff,H]
    | j+2 => simp [realSeq,Data.right,delayData,coeff,H]
  have id (x : Sig) : conv impulse x = x := by
    ext j
    simp [conv_eval,impulse]
  refine ⟨hk,by simp [delayData,coeff],by simp [delayData,coeff],?_,?_,by rw [a,b,id]⟩
  · apply firSum (r:=1)
    intro i hi
    simp [H,show i ≠ 1 by omega]
  rw [a]
  refine ⟨impulse,firSum (r:=0) ?_,id _⟩
  intro i hi
  simp [impulse,show i ≠ 0 by omega]

#eval search (delayData (1/2)) 0
#eval search (delayData (1/2)) 1
#eval search (delayData 1) 1
#eval search (delayData (3/2)) 1
#eval search (⟨[1,-1/2],[0,-1/4],1⟩ : Data) 1
set_option maxHeartbeats 4000000 in
theorem half : EnergyStable H (↑(1/2 : ℚ)) := by
  exact sound (model (1/2) (by norm_num)) (n:=1) (j:=1) (by decide +kernel)

theorem unit_failure : ¬ EnergyStable H 1 := by
  have m := model 1 (by norm_num)
  intro st
  have g : Physical H 1 := (scalar_energy_iff_gain (by norm_num) m.hzero m.summable).mp st
  rw [IO.normalize H (by norm_num : (0:ℝ) < 1),one_smul,← gain_iff m.summable,
    gain_past m.summable,act_iff m.summable] at g
  apply g
  refine ⟨(1,1),?_,?_⟩
  · simp [Box,Graph]
  ext i
  simp [act,H]
theorem unit_search (n : ℕ) : search (delayData 1) n = none := by
  apply never_accepts (model 1 (by norm_num))
  simpa [delayData] using unit_failure
end FiniteCOP.Demo
