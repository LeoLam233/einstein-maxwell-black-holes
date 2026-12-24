import TOD2_REALIZATION_ACTUAL_ORIGINAL_CUT_FROM_NATIVE_TEMPORAL_GRAPH_R3
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_CUT_SMOOTH_EUCLIDEAN_GRAPH_R3
import TOD2_REALIZATION_MP_ACTUAL_GLOBAL_ORIGINAL_CUT_CLOCK_MANIFOLD_TEMPORAL
import TOD2_REALIZATION_MP_ACTUAL_EXACT_ELECTROVAC_AND_DIRECTED_DOC_ASSEMBLY_R5
import Mathlib.Analysis.Normed.Module.Connected

/-! The actual finite MP cut is a genuine OriginalCut for the same
electrovac ambient. Its connectedness is that of Euclidean space
minus the original finite set of pole locations. -/
namespace EMClassification.MPCenters
open Set Function Topology ConverseGlue KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1620000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_original_cut_domain_connected (P:MPCenters k):
    IsConnected (univ:Set P.mpActualEuclideanCutOpen) := by
  have r : 1<Module.rank ℝ SpaceModel:=by
    rw [←Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  have I : IsConnected ((range (mpOriginalFullSpatialCLE∘P.center))ᶜ:Set SpaceModel):=
    (finite_range _).countable.isConnected_compl_of_one_lt_rank r
  have D : (P.mpActualEuclideanCutOpen:Set SpaceModel)=(range (mpOriginalFullSpatialCLE∘P.center))ᶜ:=by
    ext x
    constructor
    · intro A
      rintro ⟨i,I₀⟩
      exact (A i) I₀.symm
    · intro A i I₀
      exact A ⟨i,I₀.symm⟩
  exact connectedSpace_iff_univ.mp (isConnected_iff_connectedSpace.mp (D.symm ▸ I))

theorem OriginalMPFiniteCutData.same_actual_electrovac_admits_exact_native_original_cut
    (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) (D:OriginalMPFiniteCutData P B) (c:ℝ) :
    let e:=B.transitions P
    let U:=fun i:Fin k=>knSignedOpenRadial (-(B.width i)) (B.width i)
    let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (MPActualSignedCollar (B.width i)):=fun i=>knActualCarrierCharts (U i)
    let _ : ∀i:Fin k,ChartedSpace E (MPActualSignedCollar (B.width i)):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    let S:=P.mpActualEuclideanCutOpen
    ∀(_M:IsManifold STModel ∞ (Space e))
      (G:MetricField (Space e)) (V:(x:Space e)→TVec x)
      (J:P.actualMPExteriorOpen→E≃L[ℝ]E),
      (∀x,(J x).toContinuousLinearMap=mfderiv STModel STModel (exteriorIncl e) x)→
      (∀x u v,G (exteriorIncl e x) (J x u) (J x v)=P.actualMPManifoldExteriorMetric x u v)→
      (∀x u,FutureCausal G V (exteriorIncl e x) (J x u)↔
          FutureCausal P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver x u)→
      LorentzSignature G→
      (∀p q:(range (exteriorIncl e):Set (Space e)),CausalReach G V p.val q.val→
        CausalIn G V (range (exteriorIncl e)) p q)→
      ∃C:OriginalCut (S:=S) G V,
        C.inclusion=exteriorIncl e∘(D.nativeCutGraphOnSameSpatial P B c∘P.mpActualEuclideanCutSourceEquivalence.symm)∧
        range C.inclusion=exteriorIncl e '' {x:P.actualMPExteriorOpen|D.nativeClock P B x=c}∧
        Disjoint (sliceEdge (range C.inclusion)) (range (exteriorIncl e)) := by
  intro e U
  let _ : ∀i:Fin k,ChartedSpace KNFourProductModel (MPActualSignedCollar (B.width i)):=fun i=>knActualCarrierCharts (U i)
  let _ : ∀i:Fin k,ChartedSpace E (MPActualSignedCollar (B.width i)):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  let S:=P.mpActualEuclideanCutOpen
  let f:=exteriorIncl e
  let h:=original_exterior_openEmbedding e
  let τ:=D.nativeClock P B
  let j:=D.nativeCutGraphOnSameSpatial P B c∘P.mpActualEuclideanCutSourceEquivalence.symm
  change ∀(_M:IsManifold STModel ∞ (Space e))
    (G:MetricField (Space e)) (V:(x:Space e)→TVec x) (J:P.actualMPExteriorOpen→E≃L[ℝ]E),_
  intro M G V J DJ read ori L confinement
  let _ : IsManifold STModel ∞ (Space e):=M
  have A (x:P.actualMPExteriorOpen) : installedOpenChart («E»:=E) f h x∈atlas E (Space e):=
    Or.inl ⟨x,rfl⟩
  have C₀ := P.mp_actual_original_cut_domain_connected
  let x₀:S:=C₀.1.some
  let _ : Nonempty P.actualMPExteriorOpen:=⟨j x₀⟩
  obtain ⟨Js,Ji,Je,Jr⟩:=D.nativeCutEuclideanGraph_is_smooth_immersed_and_same_level P B c
  have T := D.nativeClock_temporal_on_actual_exterior P B
  have Ts := D.nativeClock_smooth P B
  have V₀ (x:P.actualMPExteriorOpen) :
      P.actualMPManifoldExteriorMetric x (P.actualMPManifoldExteriorObserver x)
        (P.actualMPManifoldExteriorObserver x)<0:=
    by
      rw [P.actual_mp_manifold_ext_same_observer_signature_and_contraction.2 x (P.actualMPManifoldExteriorObserver x)]
      have H:0<P.H ⟨normMPNativeSpatialProjection x.val,P.actual_mp_exterior_in_original_spatial_model x⟩:=
        zero_lt_one.trans_le (norm_mp_actual_harmonic_margin P _).1
      have A₁:axisRead 0 (P.actualMPManifoldExteriorObserver x)=1:=by
        norm_num [actualMPManifoldExteriorObserver,axisRead,eAxis]
      rw [A₁,mul_one]
      exact neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos H))
  obtain ⟨C,HC⟩:=original_ambient_actual_temporal_graph_is_original_cut
    f h A P.actualMPManifoldExteriorMetric P.actualMPManifoldExteriorObserver G V J DJ read ori L V₀
    τ Ts T confinement c j Js Ji Je Jr C₀
  have E₀ : range C.inclusion=f '' {x|τ x=c}:=by
    rw [HC,range_comp,Jr]
  refine ⟨C,HC,E₀,?_⟩
  rw [E₀]
  exact original_actual_cut_same_exterior_level_has_no_edge_within_exterior f h τ Ts.continuous c

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_cut_domain_connected
#print axioms EMClassification.MPCenters.OriginalMPFiniteCutData.same_actual_electrovac_admits_exact_native_original_cut
