import StabilityProofs.Startup
noncomputable section
namespace Multi.M5
open DiscreteIQC.OZF
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
def s (i : ℕ) : ℝ :=
  if (i%5) = 0 then (-46436208698209580862272665/25544264796320928144997171) else
  if (i%5) = 1 then (-5876106756094499942000000/25544264796320928144997171) else
  if (i%5) = 2 then (6964801029279940049000000/25544264796320928144997171) else
  if (i%5) = 3 then (-23413665865378290093230633/51088529592641856289994342) else
  if (i%5) = 4 then (43773658080539455286000000/25544264796320928144997171) else 0
theorem pers : Function.Periodic s 5 := by intro t; simp [s]
def y (i : ℕ) : ℝ :=
  if (i%5) = 0 then (-26950226469514203678089328/127721323981604640724985855) else
  if (i%5) = 1 then (-13527353044617989796728519/127721323981604640724985855) else
  if (i%5) = 2 then (32067260286199377894265261/255442647963209281449971710) else
  if (i%5) = 3 then (-26950226469514203678089328/127721323981604640724985855) else
  if (i%5) = 4 then (100771097512090437046896527/127721323981604640724985855) else 0
theorem pery : Function.Periodic y 5 := by intro t; simp [y]
def u (i : ℕ) : ℝ :=
  if i = 0 then (51741212967943229755685628/127721323981604640724985855) else
  if i = 1 then (-81000401909604975778806916/127721323981604640724985855) else
  if i = 2 then (-4044584366813899426624192/127721323981604640724985855) else
  if i = 3 then (-64667520284629975491739904/127721323981604640724985855) else 0
theorem endu (t : ℕ) (h : 4 ≤ t) : u t = 0 := by unfold u;split_ifs <;> first | rfl | omega
def v (i : ℕ) : ℝ :=
  if i = 0 then (-46436208698209580862272665/25544264796320928144997171) else
  if i = 1 then (4040287843277110489038520/25544264796320928144997171) else
  if i = 2 then (-32333760142314987745869952/25544264796320928144997171) else
  if i = 3 then (0) else 0
theorem endv (t : ℕ) (h : 4 ≤ t) : v t = 0 := by unfold v;split_ifs <;> first | rfl | omega

theorem exact_period (j : ℕ) (a : 0 < j) (b : j < 5) : ¬ Function.Periodic y j := by
  intro h
  interval_cases j
  · have l := h 0; norm_num [y] at l
  · have l := h 0; norm_num [y] at l
  · have l := h 1; norm_num [y] at l
  · have l := h 0; norm_num [y] at l

theorem orbit (t : ℕ) : row P5 s y t = 0 := by
  rw [← (row_period P5 pers pery).map_mod_nat t]
  have b := Nat.mod_lt t (show 0 < 5 by decide)
  generalize t%5 = i at *
  interval_cases i <;> norm_num [row,P5,s,y]

theorem driven (t : ℕ) : Rest P5 s y u v t := by
  apply start endu endv _ orbit
  intro i hi
  interval_cases i <;> norm_num [Rest,lag,P5,u,v,s,y]

theorem nz : y 0 ≠ 0 := by norm_num [y]

def Y : Vec 5 := fun i => y i.val
def S : Vec 5 := fun i => s i.val

theorem sample_function : ∃ f, Allowed k5 f ∧ ∀ t, f (s t) = y t := by
  have g : K (k5⁻¹ • Y) (S-k5⁻¹ • Y) := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [anchor]
    · rename_i j
      simp only [anchor_zero,anchor_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      fin_cases j <;> norm_num [anchor,Y,S,k5,s,y]
    · rename_i i
      simp only [anchor_zero,anchor_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      fin_cases i <;> norm_num [anchor,Y,S,k5,s,y]
    · rename_i i j
      simp only [anchor_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      fin_cases i <;> fin_cases j <;> norm_num [anchor,Y,S,k5,s,y]
  obtain ⟨f,hf,e⟩ := realize (by norm_num [k5]) g
  rw [inv_inv] at hf
  refine ⟨f,hf,fun t => ?_⟩
  rw [← pers.map_mod_nat t,← pery.map_mod_nat t]
  exact e ⟨t%5,Nat.mod_lt t (by decide)⟩

theorem unstable : ∃ f, Destabilises P5 k5 f := by
  obtain ⟨f,hf,e⟩ := sample_function
  exact ⟨f,hf,s,y,u,v,e,driven,pulse_energy endu,pulse_energy endv,
    divergent (by decide) pery nz endu⟩
theorem cycle : Cycle P5 5 k5 := by
  obtain ⟨f,hf,e⟩ := sample_function
  exact ⟨f,s,y,hf,pers,pery,e,orbit,0,nz⟩
end Multi.M5
