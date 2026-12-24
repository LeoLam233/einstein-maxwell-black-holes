
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_METRIC_MATRIX_R3
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A whole compact sphere collar for the actual Cartesian matrix and
its actual induced metric inverse. Both time axis and time covector
remain strictly timelike there. -/
namespace EMClassification.KNConverse
open Set Function Metric Matrix ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1930000

def knActualCompactNonsingularRoom (P:Parameters) : Set (ℝ×SpaceModel) :=
  knActualFarProfileRoom P ∩ {z|(knActualCompactPhysicalMatrix P z).det≠0 ∧
    (knActualCompactPhysicalSpatialBlock P z).det≠0}

def knActualCompactADMRoom (P:Parameters) : Set (ℝ×SpaceModel) :=
  knActualCompactNonsingularRoom P ∩ {z|knActualCompactPhysicalMatrix P z 0 0<0 ∧
    ((knActualCompactPhysicalMatrix P z)⁻¹) 0 0<0}

theorem kn_actual_same_compact_ADM_room_inverse_functions (P:Parameters) :
    IsOpen (knActualCompactNonsingularRoom P) ∧ IsOpen (knActualCompactADMRoom P) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun z=>((knActualCompactPhysicalMatrix P z)⁻¹) i j)
      (knActualCompactNonsingularRoom P)) ∧
    (∀ i j,ContDiffOn ℝ ∞ (fun z=>((knActualCompactPhysicalSpatialBlock P z)⁻¹) i j)
      (knActualCompactNonsingularRoom P)) := by
  let U:=knActualFarProfileRoom P
  let W:=knActualCompactNonsingularRoom P
  let G:=knActualCompactPhysicalMatrix P
  let h:=knActualCompactPhysicalSpatialBlock P
  have O:IsOpen U:=(kn_actual_same_BL_compact_profile_has_genuine_far_room P).1
  have C (i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) U:=
    kn_actual_compact_matrix_all_coefficients_smooth P i j
  have D (i j:Ix3):ContDiffOn ℝ ∞ (fun z=>h z i j) U:=C i.succ j.succ
  have dG:ContinuousOn (fun z=>(G z).det) U:=(actualMatrix_det_contDiffOn U G C).continuousOn
  have dh:ContinuousOn (fun z=>(h z).det) U:=(actualMatrix_det_contDiffOn U h D).continuousOn
  have a:IsOpen (U∩{z|(G z).det≠0}):=dG.isOpen_inter_preimage O (isClosed_singleton (x:=(0:ℝ))).isOpen_compl
  have b:IsOpen (U∩{z|(h z).det≠0}):=dh.isOpen_inter_preimage O (isClosed_singleton (x:=(0:ℝ))).isOpen_compl
  have S:IsOpen W:=by
    convert a.inter b using 1
    ext z
    change (z∈U ∧ (G z).det≠0 ∧ (h z).det≠0) ↔
      (z∈U ∧ (G z).det≠0)∧(z∈U ∧ (h z).det≠0)
    tauto
  have A (i j:Ix4):ContDiffOn ℝ ∞ (fun z=>(G z)⁻¹ i j) W:=
    actualMatrix_inverse_coefficient_contDiffOn W G (fun i j=>(C i j).mono inter_subset_left)
      (fun _ hz=>hz.2.1) i j
  have B (i j:Ix3):ContDiffOn ℝ ∞ (fun z=>(h z)⁻¹ i j) W:=
    actualMatrix_inverse_coefficient_contDiffOn W h (fun i j=>(D i j).mono inter_subset_left)
      (fun _ hz=>hz.2.2) i j
  refine ⟨S,?_,A,B⟩
  have p:IsOpen (W∩{z|G z 0 0<0}):=
    ((C 0 0).mono (show W⊆U from inter_subset_left)).continuousOn.isOpen_inter_preimage S isOpen_Iio
  have q:IsOpen (W∩{z|(G z)⁻¹ 0 0<0}):=(A 0 0).continuousOn.isOpen_inter_preimage S isOpen_Iio
  convert p.inter q using 1
  ext z
  change (z∈W ∧ G z 0 0<0 ∧ (G z)⁻¹ 0 0<0) ↔
    (z∈W ∧ G z 0 0<0)∧(z∈W ∧ (G z)⁻¹ 0 0<0)
  tauto

theorem kn_actual_true_compact_ADM_room_contains_whole_far_sphere (P:Parameters) :
    ∃δ>0,(Icc (0:ℝ) δ ×ˢ sphere (0:SpaceModel) 1)⊆knActualCompactADMRoom P := by
  let S:=({0}:Set ℝ) ×ˢ sphere (0:SpaceModel) 1
  let W:=knActualCompactADMRoom P
  have C:IsCompact S:=isCompact_singleton.prod (isCompact_sphere _ _)
  have WS:IsOpen W:=(kn_actual_same_compact_ADM_room_inverse_functions P).2.1
  have H:S⊆W:=by
    rintro ⟨q,n⟩ h
    have q₀:q=0:=h.1
    subst q
    obtain ⟨A,D,I,E⟩:=kn_actual_compact_matrix_known_flat_boundary P n
    have J:knActualCompactPhysicalMatrix P (0,n) 0 0= -1:=by rw [A]; simp
    refine ⟨⟨?_,D.symm ▸ (neg_ne_zero.mpr one_ne_zero),?_⟩,J.symm ▸ neg_one_lt_zero,I.symm ▸ neg_one_lt_zero⟩
    · change knActualShiftedCompactSigma P 0 (WithLp.ofLp n)≠0∧knActualShiftedCompactDelta P 0≠0
      simp [knActualShiftedCompactSigma,knActualShiftedCompactDelta]
    · rw [E,Matrix.det_one]
      exact one_ne_zero
  obtain ⟨δ,δ₀,Q⟩:=C.exists_cthickening_subset_open WS H
  refine ⟨δ,δ₀,?_⟩
  rintro ⟨q,n⟩ ⟨J,K⟩
  apply Q
  refine mem_cthickening_of_dist_le (q,n) (0,n) δ S ⟨rfl,K⟩ ?_
  change max (dist q 0) (dist n n)≤δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg J.1,dist_self,max_le_iff]
  exact ⟨J.2,δ₀.le⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_compact_ADM_room_inverse_functions
#print axioms EMClassification.KNConverse.kn_actual_true_compact_ADM_room_contains_whole_far_sphere
