import C30RSeatSpin.OriginalPhysicalTheSameMeasuredAngularDirectionsHaveOneFiniteWeightedNativeWriterWithTheirOwnExactVelocityR4
import C30RSeatSpin.OriginalPhysicalTheSameCompactFiniteAngularWriterSeparatesAllItsGenuineOppositeUnitDirectionsAtOneTimeR5
import C30RSeatSpin.OriginalPhysicalTheWholeOppositeAngularDirectionFamilyHasOneCoherentRealRotationAndItsExactQuaternionMonodromyR2
import C30RSeatSpin.OriginalPhysicalTheCompletedNativeAngularSphereUsesTheVerySameEuclideanUnitNormalsAsItsActualQuaternionSecantsR3

/-! One uniform pair of opposed points comes from the same physical
compact unit tangent space. The topological sphere marking is applied
only to those actual points, never differentiated. The output is a
single odd SO(3) map on the actual unit angular bundle. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology PairedGeometry SpinClifford
open scoped Topology Manifold ContDiff Matrix
open ActualNativeSupportedAngularMove
noncomputable section
set_option autoImplicit false

local notation "Ang" => OriginalNativeAnglePlane
local notation "Jℝ" => 𝓘(ℝ,OriginalNativeAnglePlane)

theorem the_same_true_angular_carrier_with_its_own_measured_unit_tangent_directions_has_one_global_odd_rotation_from_its_original_opposite_marks
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ChartedSpace Ang X] [IsManifold Jℝ ∞ X]
    (h : X≃ₜ actualTopologicalAngularStandardSphere)
    (γ : X→Ang→L[ℝ] Ang→L[ℝ]ℝ) (positive : ∀ x (v : Ang),v≠0→0<γ x v v)
    (K : X→Ang→(Ang→L[ℝ] Ang→L[ℝ]ℝ))
    (cts : ∀p u v,ContinuousOn (fun y=>K p y u v) (chartAt Ang p).target)
    (read : ∀ p x,x∈(chartAt Ang p).source→∀ u v : Ang,
      γ x (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) u)
        (mfderiv Jℝ Jℝ (chartAt Ang p).symm (chartAt Ang p x) v)=K p (chartAt Ang p x) u v)
    (smooth : ∀ i j : X,ContDiffOn ℝ ∞ ((chartAt Ang j) ∘ (chartAt Ang i).symm)
      ((chartAt Ang i).target ∩ (chartAt Ang i).symm ⁻¹' (chartAt Ang j).source)) :
    let Z := ActualMeasuredNativeAngularDirection γ
    let b := actualMeasuredNativeAngularBase γ
    let i := actualMeasuredNativeAngularOpposite γ
    ∃ (n : C(X,Tangent)) (J : Finset X) (M : ↥J→ActualNativeSupportedAngularMove (E:=Ang) b) (ε : ℝ),
      0<ε ∧ Injective n ∧ (∀x,dot (n x) (n x)=1) ∧
      ∃ (p m : C(Z,X)) (W : C(Z,Tangent)) (R : C(Z,SpinRealMatrix)),
        (∀j,(M j).room=chartAt Ang j.val) ∧
        (∀z,p z=actualFiniteOriginalAngularPointWriter ((Finset.univ : Finset ↥J).toList.map M) (ε,z) ∧
          m z=actualFiniteOriginalAngularPointWriter ((Finset.univ : Finset ↥J).toList.map M) (-ε,z) ∧
          p z≠m z ∧ p (i z)=m z ∧ m (i z)=p z) ∧
        (∀z,W z=(Real.sqrt (dot (actualOriginalAngularSecantProjection (n (b z)) (n (p z)) (n (m z)))
          (actualOriginalAngularSecantProjection (n (b z)) (n (p z)) (n (m z)))))⁻¹ •
            actualOriginalAngularSecantProjection (n (b z)) (n (p z)) (n (m z)) ∧
          R z=actualAngularOddSecantFrame (n (b z)) (W z)) ∧
        (∀z,(R z).transpose*R z=1 ∧ (R z).det=1) ∧
        ∀z,R (i z)=R z*actualSpinCoverDiagonal 1 := by
  classical
  intro Z b i
  have compact := (the_same_original_smooth_angular_metric_has_compact_genuine_unit_tangent_family_and_exact_native_length
    γ positive K cts read).1
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp compact
  obtain ⟨J,M,rooms,flip,covered,velocity⟩ :=
    the_same_original_angular_unit_directions_generate_finitely_many_true_chart_moves_whose_sum_writes_their_own_nonzero_tangent_in_every_selected_receiver γ smooth
  let L := (Finset.univ : Finset ↥J).toList
  let Q := L.map M
  let F := actualFiniteOriginalAngularPointWriter Q
  let D := actualFiniteOriginalAngularMoveDomain Q
  have sw (i₁ i₂ : ↥J) : ContDiffOn ℝ ∞ ((M i₂).room ∘ (M i₁).room.symm)
      ((M i₁).room.target ∩ (M i₁).room.symm ⁻¹' (M i₂).room.source) := by
    rw [rooms i₁,rooms i₂]
    exact smooth i₁.val i₂.val
  obtain ⟨d,dpos,separate⟩ :=
    the_same_actual_angular_writer_separates_both_true_directions_at_any_one_sufficiently_small_positive_time_on_the_whole_compact_family
      M L sw (by
        intro z
        obtain ⟨j,hj⟩ := covered z
        have v := velocity z j hj
        exact ⟨j,_,hj,v.1,v.2⟩)
  have swap := the_same_finite_native_writer_reads_the_opposite_family_by_reversing_its_original_real_parameter
    Q i (fun _=>rfl) (fun _ hM z=>by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hM; exact flip j z)
  obtain ⟨n,ninj,nu,_⟩ := the_same_old_angular_sphere_marking_yields_an_actual_continuous_unit_normal_in_the_secant_slots h
  let V : Set (Z×X) := {q | 0<dot (n (b q.1)) (n q.2)}
  have cV : Continuous (fun q : Z×X=>dot (n (b q.1)) (n q.2)) := by
    have v₁ : Continuous (fun q : Z×X=>n (b q.1)) := n.continuous.comp (b.continuous.comp continuous_fst)
    have v₂ : Continuous (fun q : Z×X=>n q.2) := n.continuous.comp continuous_snd
    unfold dot
    fun_prop
  have Vo : IsOpen V := isOpen_Ioi.preimage cV
  have own (z : Z) : (z,b z)∈V := by
    change 0<dot (n (b z)) (n (b z))
    rw [nu]
    exact zero_lt_one
  obtain ⟨c,cp,but⟩ :=
    the_same_actual_finite_angular_writer_owns_a_uniform_open_time_strip_in_every_physical_relation_around_its_own_compact_zero_family Q V Vo own
  let ε := min d c/2
  have mp : 0<min d c := lt_min dpos cp
  have ep : 0<ε := half_pos mp
  have e₁ : ε<d := (half_lt_self mp).trans_le (min_le_left _ _)
  have e₂ : ε<c := (half_lt_self mp).trans_le (min_le_right _ _)
  have bound : |ε|<c := by rw [abs_of_pos ep];exact e₂
  have boundNeg : |-ε|<c := by rw [abs_neg];exact bound
  have Fc : ContinuousOn F D :=
    (the_same_finite_original_angular_moves_have_one_open_continuous_domain_around_the_entire_zero_section Q).2.1
  let p : C(Z,X) := ⟨fun z=>F (ε,z),
    Fc.comp_continuous (continuous_const.prodMk continuous_id) (fun z=>(but ε z bound).1)⟩
  let m : C(Z,X) := ⟨fun z=>F (-ε,z),
    Fc.comp_continuous (continuous_const.prodMk continuous_id) (fun z=>(but (-ε) z boundNeg).1)⟩
  have distinct (z : Z) : p z≠m z := separate z ε ep e₁
  have pair (z : Z) : p (i z)=m z ∧ m (i z)=p z := by
    refine ⟨(swap ε z).symm,?_⟩
    change actualFiniteOriginalAngularPointWriter Q (-ε,i z) =
      actualFiniteOriginalAngularPointWriter Q (ε,z)
    simpa only [neg_neg] using (swap (-ε) z).symm
  obtain ⟨W,R,wread,_norm,rread,SO,odd⟩ :=
    the_same_two_true_hemisphere_marks_on_the_whole_angular_direction_family_define_one_continuous_odd_secant_rotation
      i (n.comp b) (n.comp p) (n.comp m)
      (fun z=>nu (b z)) (fun z=>nu (p z)) (fun z=>nu (m z))
      (fun z=>(but ε z bound).2) (fun z=>(but (-ε) z boundNeg).2)
      (fun z e=>distinct z (ninj e)) (fun _=>rfl)
      (fun z=>congrArg n (pair z).1) (fun z=>congrArg n (pair z).2)
  exact ⟨n,J,M,ε,ep,ninj,nu,p,m,W,R,rooms,
    fun z=>⟨rfl,rfl,distinct z,(pair z).1,(pair z).2⟩,
    fun z=>⟨wread z,rread z⟩,SO,odd⟩

#print axioms the_same_true_angular_carrier_with_its_own_measured_unit_tangent_directions_has_one_global_odd_rotation_from_its_original_opposite_marks
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
