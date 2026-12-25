import StabilityProofs.Summary
noncomputable section
namespace Multi.Period37
open DiscreteIQC.OZF
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def K37 : ℝ := 111321 / 250000

def sZ : ℕ → ℤ
  | 1 => -660133480040
  | 2 => 293830783192
  | 3 => 59522474384
  | 4 => -622075288000
  | 5 => 276193806784
  | 6 => 736822669104
  | 7 => -272606916840
  | 8 => -158283386840
  | 9 => 524806380944
  | 10 => -295367419400
  | 11 => -801849663472
  | 12 => 253967409512
  | 13 => 257628819392
  | 14 => -424305713144
  | 15 => 298757247360
  | 16 => 850515301784
  | 17 => -229524108064
  | 18 => -349296693840
  | 19 => 366975265536
  | 20 => -259002293416
  | 21 => -861808427600
  | 22 => 215578661664
  | 23 => 424474078112
  | 24 => -346203944752
  | 25 => 194364344984
  | 26 => 831742653512
  | 27 => -221182540648
  | 28 => -501949248096
  | 29 => 329992691392
  | 30 => -117186322864
  | 31 => -777273693928
  | 32 => 236289460896
  | 33 => 580766271568
  | 34 => -313260728880
  | 35 => 31953476640
  | 36 => 706120525288
  | 37 => -255752039448
  | _ => 0
def s (t : ℕ) : ℝ := sZ (t%37+1)
theorem pers : Function.Periodic s 37 := by intro t; simp [s]
def yZ : ℕ → ℤ
  | 1 => -172559519616
  | 2 => 9484127336
  | 3 => 89816
  | 4 => -155612853032
  | 5 => 1630700432
  | 6 => 206741137560
  | 7 => -327912
  | 8 => -72200
  | 9 => 112333749632
  | 10 => -10135196112
  | 11 => -235663424456
  | 12 => 290432
  | 13 => 1630642640
  | 14 => -67549271528
  | 15 => 11677792192
  | 16 => 257366599552
  | 17 => -168504
  | 18 => -34148976848
  | 19 => 42054131448
  | 20 => -283896
  | 21 => -262362084232
  | 22 => 187672
  | 23 => 67657409904
  | 24 => -32771848072
  | 25 => 143128
  | 26 => 249007460744
  | 27 => -113280
  | 28 => -102122666504
  | 29 => 25586410624
  | 30 => -29688
  | 31 => -224720165272
  | 32 => 240152
  | 33 => 137251779656
  | 34 => -18102778304
  | 35 => 29560
  | 36 => 193069992904
  | 37 => -229928
  | _ => 0
def y (t : ℕ) : ℝ := yZ (t%37+1)
theorem pery : Function.Periodic y 37 := by intro t; simp [y]
def u (i : ℕ) : ℝ :=
  if i = 0 then (463791139616) else
  if i = 1 then (-1292932521336) else
  if i = 2 then (1651762642856) else
  if i = 3 then (-723338086240) else 0
theorem endu (t : ℕ) (h : 4 ≤ t) : u t = 0 := by unfold u;split_ifs <;> first | rfl | omega
def v (i : ℕ) : ℝ :=
  if i = 0 then (-660133480040) else
  if i = 1 then (660782624392) else
  if i = 2 then (-1096078630680) else
  if i = 3 then (0) else 0
theorem endv (t : ℕ) (h : 4 ≤ t) : v t = 0 := by unfold v;split_ifs <;> first | rfl | omega

def test (i j : Fin 38) : Prop :=
  0 ≤ (yZ i - yZ j) * (111321 * (sZ i - sZ j) - 250000 * (yZ i - yZ j))
instance (i j : Fin 38) : Decidable (test i j) := by unfold test; infer_instance

private theorem line0 : ∀ j, test 0 j := by decide +kernel
private theorem line1 : ∀ j, test 1 j := by decide +kernel
private theorem line2 : ∀ j, test 2 j := by decide +kernel
private theorem line3 : ∀ j, test 3 j := by decide +kernel
private theorem line4 : ∀ j, test 4 j := by decide +kernel
private theorem line5 : ∀ j, test 5 j := by decide +kernel
private theorem line6 : ∀ j, test 6 j := by decide +kernel
private theorem line7 : ∀ j, test 7 j := by decide +kernel
private theorem line8 : ∀ j, test 8 j := by decide +kernel
private theorem line9 : ∀ j, test 9 j := by decide +kernel
private theorem line10 : ∀ j, test 10 j := by decide +kernel
private theorem line11 : ∀ j, test 11 j := by decide +kernel
private theorem line12 : ∀ j, test 12 j := by decide +kernel
private theorem line13 : ∀ j, test 13 j := by decide +kernel
private theorem line14 : ∀ j, test 14 j := by decide +kernel
private theorem line15 : ∀ j, test 15 j := by decide +kernel
private theorem line16 : ∀ j, test 16 j := by decide +kernel
private theorem line17 : ∀ j, test 17 j := by decide +kernel
private theorem line18 : ∀ j, test 18 j := by decide +kernel
private theorem line19 : ∀ j, test 19 j := by decide +kernel
private theorem line20 : ∀ j, test 20 j := by decide +kernel
private theorem line21 : ∀ j, test 21 j := by decide +kernel
private theorem line22 : ∀ j, test 22 j := by decide +kernel
private theorem line23 : ∀ j, test 23 j := by decide +kernel
private theorem line24 : ∀ j, test 24 j := by decide +kernel
private theorem line25 : ∀ j, test 25 j := by decide +kernel
private theorem line26 : ∀ j, test 26 j := by decide +kernel
private theorem line27 : ∀ j, test 27 j := by decide +kernel
private theorem line28 : ∀ j, test 28 j := by decide +kernel
private theorem line29 : ∀ j, test 29 j := by decide +kernel
private theorem line30 : ∀ j, test 30 j := by decide +kernel
private theorem line31 : ∀ j, test 31 j := by decide +kernel
private theorem line32 : ∀ j, test 32 j := by decide +kernel
private theorem line33 : ∀ j, test 33 j := by decide +kernel
private theorem line34 : ∀ j, test 34 j := by decide +kernel
private theorem line35 : ∀ j, test 35 j := by decide +kernel
private theorem line36 : ∀ j, test 36 j := by decide +kernel
private theorem line37 : ∀ j, test 37 j := by decide +kernel
theorem all_pairs (i j : Fin 38) : test i j := by
  fin_cases i
  · exact line0 j
  · exact line1 j
  · exact line2 j
  · exact line3 j
  · exact line4 j
  · exact line5 j
  · exact line6 j
  · exact line7 j
  · exact line8 j
  · exact line9 j
  · exact line10 j
  · exact line11 j
  · exact line12 j
  · exact line13 j
  · exact line14 j
  · exact line15 j
  · exact line16 j
  · exact line17 j
  · exact line18 j
  · exact line19 j
  · exact line20 j
  · exact line21 j
  · exact line22 j
  · exact line23 j
  · exact line24 j
  · exact line25 j
  · exact line26 j
  · exact line27 j
  · exact line28 j
  · exact line29 j
  · exact line30 j
  · exact line31 j
  · exact line32 j
  · exact line33 j
  · exact line34 j
  · exact line35 j
  · exact line36 j
  · exact line37 j

def Y : Vec 37 := fun i => yZ (i.val+1)
def S : Vec 37 := fun i => sZ (i.val+1)

theorem graph : K (K37⁻¹ • Y) (S-K37⁻¹ • Y) := by
  have e (i : Fin 38) : anchor (K37⁻¹ • Y) i = K37⁻¹ * (yZ i : ℝ) := by
    cases i using Fin.cases
    · norm_num [yZ]
    · rw [anchor_succ];rfl
  have d (i : Fin 38) : anchor (S-K37⁻¹ • Y) i = (sZ i : ℝ) - K37⁻¹ * (yZ i : ℝ) := by
    cases i using Fin.cases
    · norm_num [yZ,sZ]
    · rw [anchor_succ];rfl
  intro i j
  rw [e,e,d,d]
  have h := all_pairs i j
  unfold test at h
  have H : (0:ℝ) ≤ ((yZ i:ℝ) - yZ j) * (111321 * ((sZ i:ℝ) - sZ j) - 250000 * ((yZ i:ℝ) - yZ j)) := by
    exact_mod_cast h
  norm_num [K37]
  linarith only [H]

theorem sample_function : ∃ f, Allowed K37 f ∧ ∀ t, f (s t) = y t := by
  obtain ⟨f,hf,e⟩ := realize (by norm_num [K37]) graph
  rw [inv_inv] at hf
  exact ⟨f,hf,fun t => e ⟨t%37,Nat.mod_lt t (by decide)⟩⟩

theorem orbit (t : ℕ) : row P10 s y t = 0 := by
  rw [← (row_period P10 pers pery).map_mod_nat t]
  have b := Nat.mod_lt t (show 0 < 37 by decide)
  generalize t%37 = i at *
  interval_cases i <;> norm_num [row,P10,s,y,sZ,yZ]

theorem driven (t : ℕ) : Rest P10 s y u v t := by
  apply start endu endv _ orbit
  intro i hi
  interval_cases i <;> norm_num [Rest,lag,P10,u,v,s,y,sZ,yZ]

theorem nz : y 0 ≠ 0 := by norm_num [y,yZ]

theorem exact_period (j : ℕ) (a : 0 < j) (b : j < 37) : ¬ Function.Periodic y j := by
  intro h
  have e := h 0
  interval_cases j <;> norm_num [y,yZ] at e

theorem counterexample : K37 < k10 ∧ ¬ Through P10 10 K37 ∧
    Cycle P10 37 K37 ∧ ∃ f, Destabilises P10 K37 f := by
  have h : K37 < k10 := by norm_num [K37,k10]
  obtain ⟨f,hf,e⟩ := sample_function
  exact ⟨h,fun w => (not_le_of_gt h) ((M10_sharp _).mp w),
    ⟨f,s,y,hf,pers,pery,e,orbit,0,nz⟩,
    f,hf,s,y,u,v,e,driven,pulse_energy endu,pulse_energy endv,
    divergent (by decide) pery nz endu⟩
end Multi.Period37
#print axioms Multi.Period37.counterexample
#print axioms Multi.Period37.exact_period
