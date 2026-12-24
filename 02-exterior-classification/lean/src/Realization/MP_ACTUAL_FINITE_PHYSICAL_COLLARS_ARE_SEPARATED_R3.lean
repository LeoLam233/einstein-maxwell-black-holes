import TOD2_REALIZATION_MP_ACTUAL_POSITIVE_COLLAR_HOMEOMORPH_TO_ORIGINAL_EXTERIOR_R4
import TOD2_MP_TRUE_CAUSAL_COMPACT_SPEED_R5

/-! The actual finite centre family has a strictly positive
simultaneous physical attachment width. Smaller individual
collars are separated in the original punctured spacetime, not
only in a model quotient with nonphysical radial labels. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {k:ℕ}

theorem mp_actual_original_finite_centers_admit_one_separation_width
    (P:MPCenters k) :
    ∃δ>0,∀i j:Fin k,i≠j→2*δ<‖P.center i-P.center j‖ := by
  classical
  let q:=fun i j:Fin k=>if i=j then 0 else ‖P.center i-P.center j‖⁻¹
  let c:=∑i:Fin k,∑j:Fin k,q i j
  let δ:=(c+1)⁻¹/3
  have q0 (i j:Fin k):0≤q i j := by
    unfold q
    split
    · exact le_rfl
    · exact inv_nonneg.mpr (norm_nonneg _)
  have c0 : 0≤c:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>q0 i j))
  have c1 : 0<c+1:=by linarith only [c0]
  refine ⟨δ,div_pos (inv_pos.mpr c1) (by norm_num),?_⟩
  intro i j J
  have d : 0<‖P.center i-P.center j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e=>J (P.distinct e)))
  have small : q i j≤c:=
    (Finset.single_le_sum (f:=fun j=>q i j) (fun j _=>q0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i=>∑j,q i j)
        (fun i _=>Finset.sum_nonneg (fun j _=>q0 i j)) (Finset.mem_univ i))
  have qIJ : q i j=‖P.center i-P.center j‖⁻¹ := ite_eq_right J
  have D : (c+1)⁻¹<‖P.center i-P.center j‖ := by
    have E : ‖P.center i-P.center j‖⁻¹<c+1 := by rw [←qIJ];linarith only [small]
    have Le : 1/‖P.center i-P.center j‖<c+1:=by rwa [one_div]
    have L := (div_lt_iff₀ d).mp Le
    rw [←one_div]
    exact (div_lt_iff₀ c1).mpr (by simpa only [mul_comm] using L)
  have comp : 2*δ≤(c+1)⁻¹ := by
    dsimp only [δ]
    linarith only [(inv_pos.mpr c1).le]
  exact comp.trans_lt D

theorem mp_actual_original_attachment_open_targets_pairwise_disjoint
    (P:MPCenters k) (δ:ℝ) (D:∀i j:Fin k,i≠j→2*δ<‖P.center i-P.center j‖)
    (width:Fin k→ℝ) (W:∀i,width i≤δ) :
    ∀i j:Fin k,i≠j→Disjoint
      (P.mpActualOriginalCenterNearExterior i (width i):Set P.actualMPExteriorOpen)
      (P.mpActualOriginalCenterNearExterior j (width j):Set P.actualMPExteriorOpen) := by
  intro i j IJ
  rw [Set.disjoint_left]
  intro x A B
  let y:=normMPNativeSpatialProjection x.val
  have A₀ : ‖y-P.center i‖<δ:=(norm_mp_physical_coordinate_sup_le_Euclidean _).trans_lt (A.trans_le (W i))
  have B₀ : ‖y-P.center j‖<δ:=(norm_mp_physical_coordinate_sup_le_Euclidean _).trans_lt (B.trans_le (W j))
  have Z : P.center i-P.center j=-(y-P.center i)+(y-P.center j) := by abel
  have N : ‖P.center i-P.center j‖<2*δ := by
    rw [Z]
    have X := norm_add_le (-(y-P.center i)) (y-P.center j)
    rw [norm_neg] at X
    linarith only [X,A₀,B₀]
  exact (not_lt_of_ge N.le) (D i j IJ)

theorem mp_actual_original_small_physical_blowup_avoids_all_other_centers
    (P:MPCenters k) (δ:ℝ) (D:∀i j:Fin k,i≠j→2*δ<‖P.center i-P.center j‖)
    (i:Fin k) (r:ℝ) (hr:0<r) (R:r<δ) (n:KNUnitDirection)
    (j:Fin k) (IJ:j≠i) :
    P.actualMPBlowupPosition i r n.val≠P.center j := by
  intro eq
  have A:=mp_actual_Euclidean_radius_of_true_positive_radial_blowup (P.center i) r hr.le n
  change mpActualAmbientRadius (P.center i) (P.actualMPBlowupPosition i r n.val)=r at A
  rw [eq] at A
  have q:=norm_mp_physical_coordinate_sup_le_Euclidean (P.center j-P.center i)
  change ‖P.center j-P.center i‖≤mpActualAmbientRadius (P.center i) (P.center j) at q
  rw [A] at q
  linarith only [D j i IJ,R,q,hr]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_finite_centers_admit_one_separation_width
#print axioms EMClassification.MPCenters.mp_actual_original_attachment_open_targets_pairwise_disjoint
#print axioms EMClassification.MPCenters.mp_actual_original_small_physical_blowup_avoids_all_other_centers
