import TOD2_REALIZATION_MP_ACTUAL_FINITE_CUT_NATIVE_CLOCK_FORMULA_R3
import TOD2_REALIZATION_MP_ACTUAL_SPATIAL_AND_TRUE_STATIONARY_ORBIT_ENDS_R4

/-! The original cut, not just a level inequality, is one global
graph over the actual original Cartesian punctures. -/
namespace EMClassification.MPCenters
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
variable {k:ℕ}

def OriginalMPFiniteCutData.nativeCutHeightOnSameSpatial
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (τ:ℝ) (x:P.Exterior) : ℝ :=
  τ-D.nativeClock P B (P.mpActualOriginalNativeCartesianStationaryProduct (0,x))

def OriginalMPFiniteCutData.nativeCutGraphOnSameSpatial
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (τ:ℝ) (x:P.Exterior) : P.actualMPExteriorOpen :=
  P.mpActualOriginalNativeCartesianStationaryProduct (D.nativeCutHeightOnSameSpatial P B τ x,x)

theorem OriginalMPFiniteCutData.nativeCutClock_exact_same_spatial_additive
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (t:ℝ) (x:P.Exterior) :
    let A:=P.mpActualOriginalNativeCartesianStationaryProduct
    D.nativeClock P B (A (t,x))=t+D.nativeClock P B (A (0,x)) := by
  intro A
  have T (a:ℝ):axisRead 0 (A (a,x)).val=a:=
    (actual_mp_assemble_cartesian_reads_both_true_coordinates (a,x.val)).1
  have Y (a:ℝ):normMPNativeSpatialProjection (A (a,x)).val=x.val:=
    (actual_mp_assemble_cartesian_reads_both_true_coordinates (a,x.val)).2
  have R (i:Fin k):P.mpActualOriginalExteriorRadius i (A (t,x))=
      P.mpActualOriginalExteriorRadius i (A (0,x)) := by
    change mpActualAmbientRadius (P.center i) (normMPNativeSpatialProjection (A (t,x)).val)=
      mpActualAmbientRadius (P.center i) (normMPNativeSpatialProjection (A (0,x)).val)
    rw [Y t,Y 0]
  unfold OriginalMPFiniteCutData.nativeClock
  simp only [T t,T 0,R,zero_add]

theorem OriginalMPFiniteCutData.nativeCutGraph_is_embedding_and_exact_level
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B)
    (τ:ℝ) :
    let j:=D.nativeCutGraphOnSameSpatial P B τ
    IsEmbedding j∧range j={x|D.nativeClock P B x=τ}∧
      (∀x,(P.mpActualOriginalNativeCartesianStationaryProduct.symm (j x)).2=x) := by
  intro j
  let A:=P.mpActualOriginalNativeCartesianStationaryProduct
  let h:=D.nativeCutHeightOnSameSpatial P B τ
  let q:=fun x:P.actualMPExteriorOpen=>(A.symm x).2
  have H : Continuous h:=continuous_const.sub ((D.nativeClock_smooth P B).continuous.comp
    (A.continuous.comp (continuous_const.prodMk continuous_id)))
  have J : Continuous j:=A.continuous.comp (H.prodMk continuous_id)
  have Q : Continuous q:=continuous_snd.comp A.symm.continuous
  have L : LeftInverse q j:=by
    intro x
    change (A.symm (A (h x,x))).2=x
    rw [A.symm_apply_apply]
  refine ⟨L.isEmbedding Q J,?_,L⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    change D.nativeClock P B (A (h x,x))=τ
    rw [D.nativeCutClock_exact_same_spatial_additive P B]
    change (τ-D.nativeClock P B (A (0,x)))+D.nativeClock P B (A (0,x))=τ
    ring
  · intro H
    let x:=A.symm y
    have E:A x=y:=A.apply_symm_apply y
    have P₀ : x.1+D.nativeClock P B (A (0,x.2))=τ := by
      change D.nativeClock P B y=τ at H
      have W:=D.nativeCutClock_exact_same_spatial_additive P B x.1 x.2
      have Q₀ : (x.1,x.2)=x:=Prod.eta x
      change D.nativeClock P B (A (x.1,x.2))=x.1+D.nativeClock P B (A (0,x.2)) at W
      rw [Q₀,E,H] at W
      exact W.symm
    have V : (h x.2,x.2)=x := by
      apply Prod.ext
      · change τ-D.nativeClock P B (A (0,x.2))=x.1
        linarith only [P₀]
      · rfl
    exact ⟨x.2,(congrArg A V).trans E⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeCutClock_exact_same_spatial_additive
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.nativeCutGraph_is_embedding_and_exact_level
