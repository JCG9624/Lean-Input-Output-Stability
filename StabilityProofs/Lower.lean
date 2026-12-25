import StabilityProofs.M5Trees
import StabilityProofs.M10Trees
import StabilityProofs.Model
namespace Multi
open Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

theorem no_one {P : Plant} {a b : ℝ} {strict} : ¬ Data P 1 a b strict := by
  rintro ⟨x,y,_,_,_,_,_,e⟩
  simp at e
theorem blockM5_2 : ¬ Data P5 2 4604188 10000000 false := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P5 (fun j => x (j%2)+10000000*y (j%2)) (fun j => 4604188*y (j%2)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M5.P2.exclude x y ?_ ?_ sp z (mn 1).1 (mn 1).2
  · have e := rec' 0; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P5] at e; linarith only [e]
theorem blockM5_3 : ¬ Data P5 3 4604188 10000000 false := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P5 (fun j => x (j%3)+10000000*y (j%3)) (fun j => 4604188*y (j%3)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M5.P3.exclude x y ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2
  · have e := rec' 0; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P5] at e; linarith only [e]
theorem blockM5_4 : ¬ Data P5 4 4604188 10000000 false := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P5 (fun j => x (j%4)+10000000*y (j%4)) (fun j => 4604188*y (j%4)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M5.P4.exclude x y ?_ ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2 (mn 3).1 (mn 3).2
  · have e := rec' 0; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 3; norm_num [row,P5] at e; linarith only [e]
theorem blockM5_5 : ¬ Data P5 5 4604188 10000000 false := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P5 (fun j => x (j%5)+10000000*y (j%5)) (fun j => 4604188*y (j%5)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M5.P5.exclude x y ?_ ?_ ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2 (mn 3).1 (mn 3).2 (mn 4).1 (mn 4).2
  · have e := rec' 0; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 3; norm_num [row,P5] at e; linarith only [e]
  · have e := rec' 4; norm_num [row,P5] at e; linarith only [e]

theorem M5_lower {p : ℕ} {k : ℝ} (h : 0 < p) (l : p ≤ 5) (hk : k ≤ l5) :
    ¬ Cycle P5 p k := by
  intro w
  have z : Data P5 p 4604188 10000000 false := reduce_cycle (by norm_num [Regular,P5]) h w (by norm_num)
    (by unfold l5 at hk;linarith) (by simp)
  interval_cases p
  · exact no_one z
  · exact blockM5_2 z
  · exact blockM5_3 z
  · exact blockM5_4 z
  · exact blockM5_5 z
theorem blockM10_2 : ¬ Data P10 2 24576187919624 55095796362919 true := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P10 (fun j => x (j%2)+55095796362919*y (j%2)) (fun j => 24576187919624*y (j%2)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M10.P2.exclude x y ?_ ?_ sp z (mn 1).1 (mn 1).2
  · have e := rec' 0; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P10] at e; linarith only [e]
theorem blockM10_3 : ¬ Data P10 3 24576187919624 55095796362919 true := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P10 (fun j => x (j%3)+55095796362919*y (j%3)) (fun j => 24576187919624*y (j%3)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M10.P3.exclude x y ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2
  · have e := rec' 0; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P10] at e; linarith only [e]
theorem blockM10_4 : ¬ Data P10 4 24576187919624 55095796362919 true := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P10 (fun j => x (j%4)+55095796362919*y (j%4)) (fun j => 24576187919624*y (j%4)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M10.P4.exclude x y ?_ ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2 (mn 3).1 (mn 3).2
  · have e := rec' 0; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 3; norm_num [row,P10] at e; linarith only [e]
theorem blockM10_5 : ¬ Data P10 5 24576187919624 55095796362919 true := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P10 (fun j => x (j%5)+55095796362919*y (j%5)) (fun j => 24576187919624*y (j%5)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M10.P5.exclude x y ?_ ?_ ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2 (mn 3).1 (mn 3).2 (mn 4).1 (mn 4).2
  · have e := rec' 0; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 3; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 4; norm_num [row,P10] at e; linarith only [e]
theorem blockM10_6 : ¬ Data P10 6 24576187919624 55095796362919 true := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P10 (fun j => x (j%6)+55095796362919*y (j%6)) (fun j => 24576187919624*y (j%6)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M10.P6.exclude x y ?_ ?_ ?_ ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2 (mn 3).1 (mn 3).2 (mn 4).1 (mn 4).2 (mn 5).1 (mn 5).2
  · have e := rec' 0; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 3; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 4; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 5; norm_num [row,P10] at e; linarith only [e]
theorem blockM10_7 : ¬ Data P10 7 24576187919624 55095796362919 true := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P10 (fun j => x (j%7)+55095796362919*y (j%7)) (fun j => 24576187919624*y (j%7)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M10.P7.exclude x y ?_ ?_ ?_ ?_ ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2 (mn 3).1 (mn 3).2 (mn 4).1 (mn 4).2 (mn 5).1 (mn 5).2 (mn 6).1 (mn 6).2
  · have e := rec' 0; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 3; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 4; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 5; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 6; norm_num [row,P10] at e; linarith only [e]
theorem blockM10_8 : ¬ Data P10 8 24576187919624 55095796362919 true := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P10 (fun j => x (j%8)+55095796362919*y (j%8)) (fun j => 24576187919624*y (j%8)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M10.P8.exclude x y ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2 (mn 3).1 (mn 3).2 (mn 4).1 (mn 4).2 (mn 5).1 (mn 5).2 (mn 6).1 (mn 6).2 (mn 7).1 (mn 7).2
  · have e := rec' 0; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 3; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 4; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 5; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 6; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 7; norm_num [row,P10] at e; linarith only [e]
theorem blockM10_9 : ¬ Data P10 9 24576187919624 55095796362919 true := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P10 (fun j => x (j%9)+55095796362919*y (j%9)) (fun j => 24576187919624*y (j%9)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M10.P9.exclude x y ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2 (mn 3).1 (mn 3).2 (mn 4).1 (mn 4).2 (mn 5).1 (mn 5).2 (mn 6).1 (mn 6).2 (mn 7).1 (mn 7).2 (mn 8).1 (mn 8).2
  · have e := rec' 0; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 3; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 4; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 5; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 6; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 7; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 8; norm_num [row,P10] at e; linarith only [e]
theorem blockM10_10 : ¬ Data P10 10 24576187919624 55095796362919 true := by
  rintro ⟨x,y,px,py,h,sp,mn,z⟩
  have rec' (i : ℕ) : row P10 (fun j => x (j%10)+55095796362919*y (j%10)) (fun j => 24576187919624*y (j%10)) i = 0 := by
    simpa only [px.map_mod_nat,py.map_mod_nat] using h i
  simp only [sum_range_succ,sum_range_zero,sub_self,zero_add] at z
  apply M10.P10.exclude x y ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ sp z (mn 1).1 (mn 1).2 (mn 2).1 (mn 2).2 (mn 3).1 (mn 3).2 (mn 4).1 (mn 4).2 (mn 5).1 (mn 5).2 (mn 6).1 (mn 6).2 (mn 7).1 (mn 7).2 (mn 8).1 (mn 8).2 (mn 9).1 (mn 9).2
  · have e := rec' 0; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 1; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 2; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 3; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 4; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 5; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 6; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 7; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 8; norm_num [row,P10] at e; linarith only [e]
  · have e := rec' 9; norm_num [row,P10] at e; linarith only [e]

theorem M10_lower {p : ℕ} {k : ℝ} (h : 0 < p) (l : p ≤ 10) (hk : k < k10) :
    ¬ Cycle P10 p k := by
  intro w
  have z : Data P10 p 24576187919624 55095796362919 true := reduce_cycle (by norm_num [Regular,P10]) h w (by norm_num)
    (by unfold k10 at hk;linarith) (by intro _; unfold k10 at hk;linarith)
  interval_cases p
  · exact no_one z
  · exact blockM10_2 z
  · exact blockM10_3 z
  · exact blockM10_4 z
  · exact blockM10_5 z
  · exact blockM10_6 z
  · exact blockM10_7 z
  · exact blockM10_8 z
  · exact blockM10_9 z
  · exact blockM10_10 z
end Multi
