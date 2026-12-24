import TOD2_FORWARD_KN_ACTUAL_REAL_ONE_OR_TWO_ORIENTED_DEFINING_FACES_WITH_A_COMMON_INWARD_TRANSVERSE_VECTOR_PRODUCE_A_SINGLE_FIXED_PHYSICAL_TRANSLAT_HEE86B65083_M99
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 Metric
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
local notation "E" => SpaceTimeModel

theorem kn_actual_a_true_unit_orientation_on_the_original_side_has_a_single_face_sign_on_a_full_selected_collar_via_one_interior_comparison_value_without_assigning_a_sign_to_the_other_spacetime_germs
    (V W:Set E) (oV:IsOpen V) (p w:E) (s:E→ℝ) (hV:p+w∈V)
    (cont:ContinuousOn s V) (unit:∀x∈V,s x=1 ∨ s x= -1)
    (side:∀x∈W,x∈V→∀t∈Icc (0:ℝ) 1,x+t • w∈V):
    let ε:=s (p+w)
    (ε=1 ∨ ε= -1) ∧ ∀ᶠ x in 𝓝 p,x∈W∩V→s x=ε:=by
  intro ε
  have ep:=unit (p+w) hV
  have ls:∀ᶠ y in 𝓝 (p+w),s y=ε:=by
    have c:=cont.continuousAt (oV.mem_nhds hV)
    rcases ep with h|h
    · have pos:∀ᶠ y in 𝓝 (p+w),0<s y:=c (Ioi_mem_nhds (show 0<s (p+w) by linarith))
      filter_upwards [oV.mem_nhds hV,pos] with y hy py
      rcases unit y hy with a|a
      · exact a.trans h.symm
      · linarith
    · have neg:∀ᶠ y in 𝓝 (p+w),s y<0:=c (Iio_mem_nhds (show s (p+w)<0 by linarith))
      filter_upwards [oV.mem_nhds hV,neg] with y hy ny
      rcases unit y hy with a|a
      · linarith
      · exact a.trans h.symm
  have ends:∀ᶠ x in 𝓝 p,s (x+w)=ε:=(continuousAt_id.add continuousAt_const).eventually ls
  refine ⟨ep,?_⟩
  filter_upwards [ends] with x ex
  intro hx
  let F:=fun t:ℝ=>s (x+t • w)
  have cs:ContinuousOn F (Icc (0:ℝ) 1):=cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn (side x hx.1 hx.2)
  have nz(t:ℝ) (ht:t∈Icc (0:ℝ) 1):F t≠0:=by rcases unit _ (side x hx.1 hx.2 t ht) with h|h <;> change s _≠0 <;> rw [h] <;> norm_num
  have no(f:ℝ→ℝ) (c:ContinuousOn f (Icc (0:ℝ) 1)) (notZ:∀t∈Icc (0:ℝ) 1,f t≠0) (h0:f 0≤0) (h1:0≤f 1):False:=by
    obtain ⟨t,ht,h⟩:=intermediate_value_Icc zero_le_one c (show (0:ℝ)∈Icc (f 0) (f 1) from ⟨h0,h1⟩)
    exact notZ t ht h
  have f0:F 0=s x:=by simp [F]
  have f1:F 1=ε:=by simpa only [F,one_smul] using ex
  rcases unit x hx.2 with a|a <;> rcases ep with b|b
  · exact a.trans b.symm
  · exact (no (fun t=> -F t) cs.neg (fun t ht=>neg_ne_zero.mpr (nz t ht)) (by rw [f0,a];norm_num) (by rw [f1];change 0≤ -s (p+w);rw [b];norm_num)).elim
  · exact (no F cs nz (by rw [f0,a];norm_num) (by rw [f1];change 0≤s (p+w);rw [b];norm_num)).elim
  · exact a.trans b.symm
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_true_unit_orientation_on_the_original_side_has_a_single_face_sign_on_a_full_selected_collar_via_one_interior_comparison_value_without_assigning_a_sign_to_the_other_spacetime_germs
