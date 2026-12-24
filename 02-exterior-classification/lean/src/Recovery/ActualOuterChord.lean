import integration_tod3.SpinActualSpatialVolumeOverlap
import Mathlib.Analysis.Calculus.MeanValue

/-! C30R's angular comparison in the genuine Cartesian end can use
two actual Euclidean chords, so it needs no geodesic-existence
argument and does not pass through the compact core. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford
open scoped Topology BigOperators
noncomputable section
 
theorem actual_outer_unit_at_most_one_large_axis {v : SpaceModel} (V : ‖v‖=1)
    (i j : Ix3) (nij : i≠j) (hi : (3/4:ℝ)< |v i|) (hj : (3/4:ℝ)< |v j|) : False := by
  have N := EuclideanSpace.real_norm_sq_eq v
  rw [V,one_pow] at N
  have K (a : Ix3) (h : (3/4:ℝ)< |v a|) : (9/16:ℝ)<(v a)^2 := by
    rw [←sq_abs]
    nlinarith only [h,abs_nonneg (v a),mul_pos (sub_pos.mpr h) (by positivity : 0 < |v a| + 3/4)]
  have B : ((v i)^2+(v j)^2)≤∑ a : Ix3,(v a)^2 := by
    have P : (∑ k∈({i,j}:Finset Ix3),(v k)^2)=(v i)^2+(v j)^2 :=
      Finset.sum_pair (f:=fun k : Ix3=>(v k)^2) nij
    rw [←P]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _=>sq_nonneg (v k))
  linarith only [N,B,K i hi,K j hj]

theorem actual_outer_two_unit_vectors_have_shared_axis (v w : SpaceModel)
    (V : ‖v‖=1) (W : ‖w‖=1) :
    ∃ j : Ix3,|v j|≤(3/4:ℝ) ∧ |w j|≤(3/4:ℝ) := by
  classical
  by_contra h
  have J (j : Ix3) : (3/4:ℝ)< |v j| ∨ (3/4:ℝ)< |w j| := by
    have k : ¬(|v j|≤(3/4:ℝ) ∧ |w j|≤(3/4:ℝ)) := fun k=>h ⟨j,k⟩
    exact (not_and_or.mp k).imp (lt_of_not_ge) (lt_of_not_ge)
  rcases J 0 with a | a <;> rcases J 1 with b | b <;> rcases J 2 with c | c <;> first
  | exact actual_outer_unit_at_most_one_large_axis V 0 1 (by decide) a b
  | exact actual_outer_unit_at_most_one_large_axis V 0 2 (by decide) a c
  | exact actual_outer_unit_at_most_one_large_axis V 1 2 (by decide) b c
  | exact actual_outer_unit_at_most_one_large_axis W 0 1 (by decide) a b
  | exact actual_outer_unit_at_most_one_large_axis W 0 2 (by decide) a c
  | exact actual_outer_unit_at_most_one_large_axis W 1 2 (by decide) b c

theorem actual_outer_unit_axis_chord_radius (v : SpaceModel) (V : ‖v‖=1)
    (j : Ix3) (J : |v j|≤(3/4:ℝ)) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (1/4:ℝ)≤‖(1-t) • v+t • endUnitAxis j‖ := by
  have N := EuclideanSpace.real_norm_sq_eq v
  rw [V,one_pow,Fin.sum_univ_three] at N
  let u := (1-t) • v+t • endUnitAxis j
  have X (k : Ix3) : u k=(1-t)*v k+t*(if j=k then 1 else 0) := rfl
  have D : ‖u‖^2=(1-t)^2+t^2+2*(1-t)*t*v j := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,X 0,X 1,X 2]
    have R := congrArg (fun r : ℝ=>(1-t)^2*r) N
    fin_cases j
    · norm_num
      change ((1-t)*v 0+t)^2+((1-t)*v 1)^2+((1-t)*v 2)^2=(1-t)^2+t^2+2*(1-t)*t*v 0
      nlinarith only [R]
    · norm_num
      change ((1-t)*v 0)^2+((1-t)*v 1+t)^2+((1-t)*v 2)^2=(1-t)^2+t^2+2*(1-t)*t*v 1
      nlinarith only [R]
    · norm_num
      change ((1-t)*v 0)^2+((1-t)*v 1)^2+((1-t)*v 2+t)^2=(1-t)^2+t^2+2*(1-t)*t*v 2
      nlinarith only [R]
  have low : -(3/4:ℝ)≤v j := (abs_le.mp J).1
  have pp : 0≤(1-t)*t := mul_nonneg (sub_nonneg.mpr ht.2) ht.1
  have A := mul_nonneg pp (show 0≤v j+3/4 by linarith only [low])
  have B : (1/8:ℝ)≤‖u‖^2 := by nlinarith only [D,A,sq_nonneg (t-1/2)]
  have C : (1/4:ℝ)≤‖u‖ := by
    by_contra! h
    have L := mul_pos (sub_pos.mpr h) (show 0<(1/4:ℝ)+‖u‖ by positivity)
    nlinarith only [B,L]
  exact C

theorem actual_outer_cartesian_chord_segment_stays_far (v : SpaceModel) (V : ‖v‖=1)
    (j : Ix3) (J : |v j|≤(3/4:ℝ)) (r : ℝ) (r0 : 0≤r) (x : SpaceModel)
    (hx : x∈segment ℝ (r • v) (r • endUnitAxis j)) : r/4≤‖x‖ := by
  obtain ⟨a,b,ha,hb,hab,hx⟩ := hx
  have e : a=1-b := by linarith only [hab]
  have hh : b∈Icc (0:ℝ) 1 := ⟨hb,by linarith only [hab,ha]⟩
  have Q := actual_outer_unit_axis_chord_radius v V j J b hh
  rw [e] at hx
  have E : (1-b) • (r • v)+b • (r • endUnitAxis j)=
      r • ((1-b) • v+b • endUnitAxis j) := by
    rw [smul_add,smul_comm (1-b),smul_comm b]
  rw [←hx,E,norm_smul,Real.norm_of_nonneg r0]
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left Q r0

#print axioms actual_outer_two_unit_vectors_have_shared_axis
#print axioms actual_outer_unit_axis_chord_radius
#print axioms actual_outer_cartesian_chord_segment_stays_far
end
end EMClassification.Tod3.Recovery
