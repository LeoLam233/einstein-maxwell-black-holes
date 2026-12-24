import integration_tod3.SpinActualBarycentricCommonStarsOnARealCoreAreContractible
import integration_tod3.SpinActualOriginalSphericalCollarUsesOneNativeAnnularSpatialChart
import integration_tod3.RestActualPhysicalVectorDivergenceProduction

/-! An explicit relative boundary seed for a genuine original
spherical cut. It is a homeomorphism onto the octahedron complex,
not an assumed framing or arbitrary nerve. The two simplex
coordinates for each real angular axis are the two signed pieces
of that very zone's original Euclidean angular coordinate. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Metric SpinClifford Tod4 RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15600000

abbrev ActualSpinOctaVertex := Ix3×Bool

def actualSpinOctahedralComplex : Set (Finset ActualSpinOctaVertex) :=
  {t | ∀ i : Ix3,¬((i,false)∈t ∧ (i,true)∈t)}

def actualSpinAngularL1 (x : SpaceModel) : ℝ := ∑ i : Ix3,|x i|

def actualSpinOctahedralDifferenceVector (v : ActualSpinOctaVertex→ℝ) : SpaceModel :=
  ∑ i : Ix3,(v (i,false)-v (i,true)) • endUnitAxis i

theorem actual_spin_actual_octahedral_difference_vector_reads_the_three_original_spatial_coordinates
    (v : ActualSpinOctaVertex→ℝ) (i : Ix3) :
    actualSpinOctahedralDifferenceVector v i=v (i,false)-v (i,true) := by
  classical
  unfold actualSpinOctahedralDifferenceVector
  rw [show (∑ j : Ix3,(v (j,false)-v (j,true)) • endUnitAxis j) i=
      ∑ j : Ix3,(v (j,false)-v (j,true))*(endUnitAxis j i) by
        change restActualSpatialAxisRead i (∑ j : Ix3,(v (j,false)-v (j,true)) • endUnitAxis j)=_
        have h (j : Ix3) : restActualSpatialAxisRead i (endUnitAxis j)=endUnitAxis j i := rfl
        simp only [map_sum,map_smul,smul_eq_mul,h]]
  rw [Finset.sum_eq_single i]
  · simp [endUnitAxis]
  · intro j _ hji
    simp [endUnitAxis,hji,Ne.symm hji]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem actual_spin_sum_of_the_six_octahedron_slots_reads_the_two_signed_slots_at_each_of_the_three_true_axes
    (v : ActualSpinOctaVertex→ℝ) :
    (∑ j : ActualSpinOctaVertex,v j)=∑ i : Ix3,(v (i,false)+v (i,true)) := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool,add_comm]

theorem actual_spin_one_barycentric_angular_point_reads_its_unique_signed_parts_and_actual_L1_radius_one
    (v : actualSpinBarycentricUnderlying actualSpinOctahedralComplex) :
    (∀ i : Ix3,max (actualSpinOctahedralDifferenceVector v.val i) 0=v.val (i,false) ∧
      max (-actualSpinOctahedralDifferenceVector v.val i) 0=v.val (i,true)) ∧
    actualSpinAngularL1 (actualSpinOctahedralDifferenceVector v.val)=1 := by
  obtain ⟨t,ht,nn,total,support⟩ := v.property
  have one (i : Ix3) : v.val (i,false)=0∨v.val (i,true)=0 := by
    by_cases H : (i,false)∈t
    · exact Or.inr (support _ (fun J=>ht i ⟨H,J⟩))
    · exact Or.inl (support _ H)
  have a (i : Ix3) : max (actualSpinOctahedralDifferenceVector v.val i) 0=v.val (i,false) ∧
      max (-actualSpinOctahedralDifferenceVector v.val i) 0=v.val (i,true) := by
    rw [actual_spin_actual_octahedral_difference_vector_reads_the_three_original_spatial_coordinates]
    rcases one i with h|h
    · rw [h,zero_sub,neg_neg,max_eq_right (neg_nonpos.mpr (nn _)),max_eq_left (nn _)] <;> simp
    · rw [h,sub_zero,max_eq_left (nn _),max_eq_right (neg_nonpos.mpr (nn _))] <;> simp
  refine ⟨a,?_⟩
  have k (i : Ix3) : |actualSpinOctahedralDifferenceVector v.val i|=v.val (i,false)+v.val (i,true) := by
    rw [actual_spin_actual_octahedral_difference_vector_reads_the_three_original_spatial_coordinates]
    rcases one i with h|h
    · rw [h,zero_sub,abs_neg,abs_of_nonneg (nn _),zero_add]
    · rw [h,sub_zero,abs_of_nonneg (nn _),add_zero]
  unfold actualSpinAngularL1
  simp_rw [k]
  rwa [actual_spin_sum_of_the_six_octahedron_slots_reads_the_two_signed_slots_at_each_of_the_three_true_axes] at total

theorem actual_spin_positive_angular_L1_radius_of_every_nonzero_original_spatial_point
    (x : SpaceModel) (hx : x≠0) : 0<actualSpinAngularL1 x := by
  have H : ∃ i : Ix3,x i≠0 := by
    by_contra! H
    apply hx
    apply PiLp.ext
    intro i
    exact H i
  obtain ⟨i,hi⟩ := H
  exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum (fun j _=>abs_nonneg (x j)) (Finset.mem_univ i))

def actualSpinAngularOctahedronWeights (x : SpaceModel) (i : ActualSpinOctaVertex) : ℝ :=
  (if i.2 then max (-x i.1) 0 else max (x i.1) 0)/actualSpinAngularL1 x

theorem actual_spin_every_nonzero_actual_spatial_angular_point_gives_a_genuine_octahedron_barycentric_point
    (x : SpaceModel) (hx : x≠0) :
    actualSpinAngularOctahedronWeights x∈actualSpinBarycentricUnderlying actualSpinOctahedralComplex := by
  classical
  let w := actualSpinAngularOctahedronWeights x
  let r := actualSpinAngularL1 x
  let t := Finset.univ.filter (fun i : ActualSpinOctaVertex=>0<w i)
  have rp : 0<r := actual_spin_positive_angular_L1_radius_of_every_nonzero_original_spatial_point x hx
  have parts (i : Ix3) : w (i,false)+w (i,true)=|x i|/r := by
    change max (x i) 0/r+max (-x i) 0/r=|x i|/r
    rw [←add_div]
    by_cases h : 0≤x i
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero,abs_of_nonneg h]
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [max_eq_right h',max_eq_left (neg_nonneg.mpr h'),zero_add,abs_of_nonpos h']
  have price (i : ActualSpinOctaVertex) : 0≤w i := by
    change 0≤(if i.2 then max (-x i.1) 0 else max (x i.1) 0)/r
    apply div_nonneg _ rp.le
    split_ifs
    · exact le_max_right _ _
    · exact le_max_right _ _
  refine ⟨t,?_,⟨price,?_,?_⟩⟩
  · intro i both
    have a : 0<w (i,false) := (Finset.mem_filter.mp both.1).2
    have b : 0<w (i,true) := (Finset.mem_filter.mp both.2).2
    by_cases H : 0≤x i
    · change 0<max (-x i) 0/r at b
      rw [max_eq_right (neg_nonpos.mpr H),zero_div] at b
      exact lt_irrefl _ b
    · change 0<max (x i) 0/r at a
      rw [max_eq_right (le_of_lt (lt_of_not_ge H)),zero_div] at a
      exact lt_irrefl _ a
  · rw [actual_spin_sum_of_the_six_octahedron_slots_reads_the_two_signed_slots_at_each_of_the_three_true_axes]
    change (∑ i : Ix3, (w (i,false)+w (i,true))) = 1
    rw [Finset.sum_congr rfl (fun i _ => parts i), ←Finset.sum_div]
    exact div_self rp.ne'

  · intro j hj
    have H : ¬0<w j := fun p=>hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩)
    exact le_antisymm (le_of_not_gt H) (price j)

theorem actual_spin_octahedral_difference_of_the_original_angular_weights_recovers_the_same_scaled_true_spatial_vector
    (x : SpaceModel) (i : Ix3) :
    actualSpinOctahedralDifferenceVector (actualSpinAngularOctahedronWeights x) i=
      x i/actualSpinAngularL1 x := by
  rw [actual_spin_actual_octahedral_difference_vector_reads_the_three_original_spatial_coordinates]
  change max (x i) 0/actualSpinAngularL1 x-max (-x i) 0/actualSpinAngularL1 x=_
  rw [←sub_div]
  by_cases h : 0≤x i
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · have j := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right j,max_eq_left (neg_nonneg.mpr j),zero_sub,neg_neg]

#print axioms actual_spin_one_barycentric_angular_point_reads_its_unique_signed_parts_and_actual_L1_radius_one
#print axioms actual_spin_every_nonzero_actual_spatial_angular_point_gives_a_genuine_octahedron_barycentric_point
#print axioms actual_spin_octahedral_difference_of_the_original_angular_weights_recovers_the_same_scaled_true_spatial_vector
end
end EMClassification.Tod3.SpinObstruction

