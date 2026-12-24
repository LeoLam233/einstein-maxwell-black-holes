import TOD2_FORWARD_KN_ACTUAL_PUBLIC_KILLING_NORM_FORCES_UNBOUNDED_REAL_BOYER_LINDQUIST_RADIUS_M16

/-! Preserve the actual inverse, generator, metric and Faraday reads of
the *very same* arbitrary KN matching, and find its unbounded radial
end directly from the original stationary normalization. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

structure ActualKNForwardMatchedPair (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) where
  toFun : M→KNCarrier
  invFun : KNCarrier→M
  mapsInv : MapsTo invFun (KNregion p) H.outside
  left_inv : LeftInvOn invFun toFun H.outside
  right_inv : RightInvOn invFun toFun (KNregion p)
  smooth : ContMDiffOn STModel KNLocalModel ∞ toFun H.outside
  inv_smooth : ContMDiffOn KNLocalModel STModel ∞ invFun (KNregion p)
  read : ∀x∈H.outside,∃hx:toFun x∈KNregion p,
    let J:=mfderiv STModel KNLocalModel toFun x
    let y:=toFun x
    let z:=KNchartPoint p hx
    KNslots y (J (α • H.T x))=(1,0,0) ∧
    (∀u v,H.g x u v=p.metric z (KNslots y (J u)) (KNslots y (J v))) ∧
    ∀u v,H.F x u v=p.electric*(Real.cos θ*p.unitElectricRaw z (KNslots y (J u)) (KNslots y (J v))+
      Real.sin θ*KNPointStar p y (J u) (J v))

theorem kn_actual_any_published_match_has_the_same_normalized_marked_pair_and_radial_escape
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (m:MatchesElectricKNAt H p α θ) :
    ∃C:ActualKNForwardMatchedPair H p α θ,
      ∀B:ℝ,∃R:ℝ,∀x:SpaceModel,R<‖x‖→B<(C.toFun (H.selectedEnd.ι x)).2.1 := by
  obtain ⟨_,normal,f,g,gi,li,ri,fs,gs,rd⟩:=m
  let C:ActualKNForwardMatchedPair H p α θ:=⟨f,g,gi,li,ri,fs,gs,rd⟩
  refine ⟨C,p.kn_actual_same_original_Killing_norm_marks_the_unbounded_radial_end H α normal f ?_⟩
  intro x X
  obtain ⟨z,T,G,_⟩:=C.read x X
  refine ⟨z,?_⟩
  have w:=G (α • H.T x) (α • H.T x)
  rw [T] at w
  exact w

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_any_published_match_has_the_same_normalized_marked_pair_and_radial_escape
