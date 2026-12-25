import StabilityProofs.Startup
noncomputable section
namespace Multi.M10
open DiscreteIQC.OZF
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
def s (i : ℕ) : ℝ :=
  if (i%10) = 0 then (55095796362919/24576187919624) else
  if (i%10) = 1 then (-5959139188629/2234198901784) else
  if (i%10) = 2 then (71166084428119/24576187919624) else
  if (i%10) = 3 then (62737080470057/24576187919624) else
  if (i%10) = 4 then (-117716878417481/24576187919624) else
  if (i%10) = 5 then (-55095796362919/24576187919624) else
  if (i%10) = 6 then (5959139188629/2234198901784) else
  if (i%10) = 7 then (-71166084428119/24576187919624) else
  if (i%10) = 8 then (-62737080470057/24576187919624) else
  if (i%10) = 9 then (117716878417481/24576187919624) else 0
theorem pers : Function.Periodic s 10 := by intro t; simp [s]
def y (i : ℕ) : ℝ :=
  if (i%10) = 0 then (1) else
  if (i%10) = 1 then (-1) else
  if (i%10) = 2 then (1) else
  if (i%10) = 3 then (1) else
  if (i%10) = 4 then (-1) else
  if (i%10) = 5 then (-1) else
  if (i%10) = 6 then (1) else
  if (i%10) = 7 then (-1) else
  if (i%10) = 8 then (-1) else
  if (i%10) = 9 then (1) else 0
theorem pery : Function.Periodic y 10 := by intro t; simp [y]
def u (i : ℕ) : ℝ :=
  if i = 0 then (25211285759563/12288093959812) else
  if i = 1 then (13013161867187/12288093959812) else
  if i = 2 then (-193683812491417/24576187919624) else
  if i = 3 then (31652232949995/6144046979906) else 0
theorem endu (t : ℕ) (h : 4 ≤ t) : u t = 0 := by unfold u;split_ifs <;> first | rfl | omega
def v (i : ℕ) : ℝ :=
  if i = 0 then (55095796362919/24576187919624) else
  if i = 1 then (14473952908953/12288093959812) else
  if i = 2 then (17441026319385/2234198901784) else
  if i = 3 then (0) else 0
theorem endv (t : ℕ) (h : 4 ≤ t) : v t = 0 := by unfold v;split_ifs <;> first | rfl | omega

theorem exact_period (j : ℕ) (a : 0 < j) (b : j < 10) : ¬ Function.Periodic y j := by
  intro h
  interval_cases j
  · have l := h 0; norm_num [y] at l
  · have l := h 1; norm_num [y] at l
  · have l := h 2; norm_num [y] at l
  · have l := h 0; norm_num [y] at l
  · have l := h 0; norm_num [y] at l
  · have l := h 2; norm_num [y] at l
  · have l := h 0; norm_num [y] at l
  · have l := h 0; norm_num [y] at l
  · have l := h 1; norm_num [y] at l

theorem orbit (t : ℕ) : row P10 s y t = 0 := by
  rw [← (row_period P10 pers pery).map_mod_nat t]
  have b := Nat.mod_lt t (show 0 < 10 by decide)
  generalize t%10 = i at *
  interval_cases i <;> norm_num [row,P10,s,y]

theorem driven (t : ℕ) : Rest P10 s y u v t := by
  apply start endu endv _ orbit
  intro i hi
  interval_cases i <;> norm_num [Rest,lag,P10,u,v,s,y]

theorem nz : y 0 ≠ 0 := by norm_num [y]

def sat (t : ℝ) := max (-1) (min 1 (k10*t))
theorem odd : Function.Odd sat := by
  intro t
  unfold sat
  simp only [max_def,min_def];split_ifs <;> linarith
theorem allowed : Allowed k10 sat := clip (by norm_num [k10])
theorem samples (t : ℕ) : sat (s t) = y t := by
  rw [← pers.map_mod_nat t,← pery.map_mod_nat t]
  have b := Nat.mod_lt t (show 0 < 10 by decide)
  generalize t%10 = i at *
  interval_cases i <;> norm_num [sat,s,y,k10,max_def,min_def]

theorem unstable : Destabilises P10 k10 sat :=
  ⟨allowed,s,y,u,v,samples,driven,pulse_energy endu,pulse_energy endv,
    divergent (by decide) pery nz endu⟩
theorem cycle : Cycle P10 10 k10 := ⟨sat,s,y,allowed,pers,pery,samples,orbit,0,nz⟩
end Multi.M10
