import integration_tod3.RecoveryActualEuclideanMotionGermUniqueness
import integration_tod3.SpinActualSpatialVolumeAtlas

/-! From actual changes of the Euclidean charts derive the germ motion,
its uniqueness, its locally constant overlap cocycle, and one developing
map. No artificial global frame or group-valued transition data remain
among the hypotheses. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford Metric
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000

theorem actual_recovery_rigid_transition_of_flat_original_overlap
    {B : Type*} [TopologicalSpace B] (t e : OpenPartialHomeomorph B SpaceModel)
    (x : B) (tx : x∈t.source) (ex : x∈e.source)
    (C : ∀ y∈t.source∩e.source,ContDiffAt ℝ 2 (t ∘ e.symm) (e y))
    (gram : ∀ y∈t.source∩e.source,(actualNativeSpatialJacobian (t ∘ e.symm) (e y)).transpose*
      actualNativeSpatialJacobian (t ∘ e.symm) (e y)=1) :
    ∃ g : ActualRecoveryEuclideanMotion,(t : B→SpaceModel)=ᶠ[𝓝 x](fun y=>g • e y) := by
  let W := e.target∩e.symm ⁻¹' t.source
  have Wo : IsOpen W := e.symm.continuousOn.isOpen_inter_preimage e.open_target t.open_source
  have xW : e x∈W := ⟨e.map_source ex,by change e.symm (e x)∈t.source; rwa [e.left_inv ex]⟩
  obtain ⟨r,rp,rW⟩ := Metric.isOpen_iff.mp Wo (e x) xW
  let V := ball (e x) r
  let f : SpaceModel→SpaceModel := t ∘ e.symm
  have Cs (z : SpaceModel) (hz : z∈V) : ContDiffAt ℝ 2 f z := by
    have w := rW hz
    have D := C (e.symm z) ⟨w.2,e.map_target w.1⟩
    rwa [e.right_inv w.1] at D
  have E (z : SpaceModel) (hz : z∈V) : (actualNativeSpatialJacobian f z).transpose*
      actualNativeSpatialJacobian f z=1 := by
    have w := rW hz
    have D := gram (e.symm z) ⟨w.2,e.map_target w.1⟩
    rwa [e.right_inv w.1] at D
  obtain ⟨U,b,_,H⟩ := actual_recovery_flat_transition_one_original_Euclidean_motion f V
    isOpen_ball (convex_ball _ _).isPreconnected _ (mem_ball_self rp)
    (fun z hz=>(Cs z hz).contDiffWithinAt) E
  refine ⟨actualRecoveryMakeEuclideanMotion U b,?_⟩
  have cont := e.continuousOn.continuousAt (e.open_source.mem_nhds ex)
  filter_upwards [cont.eventually (ball_mem_nhds _ rp),e.open_source.eventually_mem ex] with y hy hs
  have D := H (e y) hy
  change t (e.symm (e y))=U (e y)+b at D
  rwa [e.left_inv hs] at D

theorem actual_recovery_development_of_original_rigid_germs
    {B : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    (b : B) (K : B→OpenPartialHomeomorph B SpaceModel) (inside : ∀ i,i∈(K i).source)
    (localMoves : ∀ i j x,x∈(K i).source → x∈(K j).source →
      ∃ g : ActualRecoveryEuclideanMotion,(K i : B→SpaceModel)=ᶠ[𝓝 x](fun y=>g • K j y)) :
    ∃ Y : B→SpaceModel,∀ i x,x∈(K i).source →
      ∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel,∃ c : SpaceModel,Y=ᶠ[𝓝 x](fun y=>U (K i y)+c) := by
  classical
  let m (i j x : B) : ActualRecoveryEuclideanMotion := if h : x∈(K i).source∩(K j).source
    then (localMoves i j x h.1 h.2).choose else 1
  have G (i j x : B) (hi : x∈(K i).source) (hj : x∈(K j).source) :
      (K i : B→SpaceModel)=ᶠ[𝓝 x](fun y=>m i j x • K j y) := by
    simpa only [m,dite_eq_left (show x∈(K i).source∩(K j).source from ⟨hi,hj⟩)]
      using (localMoves i j x hi hj).choose_spec
  let A : ActualFlatDevelopingAtlas B ActualRecoveryEuclideanMotion SpaceModel :=
    { U := fun i=>(K i).source
      open_U := fun i=>(K i).open_source
      mem_U := inside
      read := fun i y=>K i y
      motion := m
      same := by
        intro i x hx
        apply actual_recovery_euclidean_motion_faithful_in_original_open_chart (K i) x hx
        filter_upwards [G i i x hx hx] with y hy
        simpa only [one_smul] using hy.symm
      comp := by
        intro i j k x hi hj hk
        apply actual_recovery_euclidean_motion_faithful_in_original_open_chart (K k) x hk
        filter_upwards [G i j x hi hj,G j k x hj hk,G i k x hi hk] with y ij jk ik
        change (m i j x*m j k x) • K k y=m i k x • K k y
        rw [mul_smul,←jk,←ij,←ik]
      overlap := fun i j x hi hj=>(G i j x hi hj).self_of_nhds
      germ := by
        intro i j x hi hj
        have N : ∀ᶠ y in 𝓝 x,(K i : B→SpaceModel)=ᶠ[𝓝 y](fun z=>m i j x • K j z) :=
          eventually_eventually_nhds.2 (G i j x hi hj)
        filter_upwards [N,(K i).open_source.eventually_mem hi,(K j).open_source.eventually_mem hj] with y yh yi yj
        exact actual_recovery_euclidean_motion_faithful_in_original_open_chart (K j) y yj
          (m i j y) (m i j x) ((G i j y yi yj).symm.trans yh) }
  obtain ⟨Y,H⟩ := A.exists_one_actual_developing_map b
  refine ⟨Y,fun i x hx=>?_⟩
  obtain ⟨g,rg⟩ := H i x hx
  obtain ⟨U,c,M⟩ := actual_recovery_euclidean_motion_realization g
  exact ⟨U,c,rg.trans (Filter.Eventually.of_forall (fun y=>M (K i y)))⟩

theorem ActualSpatialMetricAtlas.actual_development_of_locally_Euclidean_metric_atlas
    {B : Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    (A : ActualSpatialMetricAtlas B) (b : B)
    (hδ : ∀ i z,z∈(A.chart i).target → A.metric i z=1)
    (C : ∀ i j x,x∈(A.chart i).source∩(A.chart j).source →
      ContDiffAt ℝ 2 (A.chart i ∘ (A.chart j).symm) (A.chart j x)) :
    ∃ Y : B→SpaceModel,∀ i x,x∈(A.chart i).source →
      ∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel,∃ c : SpaceModel,Y=ᶠ[𝓝 x](fun y=>U (A.chart i y)+c) := by
  apply actual_recovery_development_of_original_rigid_germs b A.chart A.memSource
  intro i j x hi hj
  apply actual_recovery_rigid_transition_of_flat_original_overlap (A.chart i) (A.chart j) x hi hj (C i j)
  intro y hy
  let e := A.chart j
  let t := A.chart i
  let f : SpaceModel→SpaceModel := t ∘ e.symm
  have W := A.metricTransition j i y ⟨hy.2,hy.1⟩
  change A.metric j (e y)=(actualNativeSpatialJacobian f (e y)).transpose*A.metric i (t (e.symm (e y)))*
    actualNativeSpatialJacobian f (e y) at W
  rw [e.left_inv hy.2,hδ j _ (e.map_source hy.2),hδ i _ (t.map_source hy.1),mul_one] at W
  exact W.symm

#print axioms actual_recovery_rigid_transition_of_flat_original_overlap
#print axioms actual_recovery_development_of_original_rigid_germs
#print axioms ActualSpatialMetricAtlas.actual_development_of_locally_Euclidean_metric_atlas
end
end EMClassification.Tod3.Recovery
