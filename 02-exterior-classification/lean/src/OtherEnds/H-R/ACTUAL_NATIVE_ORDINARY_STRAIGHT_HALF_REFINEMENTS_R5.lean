import TOD6_OTHER_END_ACTUAL_LOCAL_ROOM_EXACT_CENTER_NHDS_R4
import TOD6_OTHER_END_ACTUAL_ORDINARY_OWN_SIGNED_NULL_METRIC_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- From the same original ordinary box, straighten the one real
outside side without making any assertion about artificial filled
points. The old exterior germ thus has a connected-neighborhood base. -/
theorem ClassificationInput.ActualHorizonGraphBox.ordinary_actual_connected_exterior_refinements
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) :
    ∀ U ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ U ∧ IsPreconnected (H.outside ∩ W) := by
  let e := extChartAt STModel p
  let z := e p
  let L := (fluxBoxFrame 1 (by norm_num)).trans D.L
  let T : ℝ × SpaceModel → ℝ × SpaceModel := fun q => (D.b q.2-q.1,q.2)
  let C : M → ℝ × SpaceModel := fun q => L.symm (e q-z)
  let A : ℝ × SpaceModel → SpaceTimeModel := fun q => z+L (T q)
  let j := e.symm ∘ A
  let k := T ∘ C
  have he : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source he
  have hL : Continuous T := ((D.lip.continuous.comp continuous_snd).sub continuous_fst).prodMk continuous_snd
  have hA : Continuous A := continuous_const.add (L.continuous.comp hL)
  have hZ : T 0 = 0 := by simp [T,D.center]
  have hA0 : A 0 = z := by simp [A,hZ]
  have hJ0 : j 0 = p := by rw [show j 0 = e.symm (A 0) from rfl,hA0]; exact e.left_inv he
  have hC0 : C p = 0 := by simp [C,z]
  have hK0 : k p = 0 := by simp [k,hC0,hZ]
  have hE : ContinuousAt e p := (continuousOn_extChartAt p).continuousAt
    ((isOpen_extChartAt_source p).mem_nhds he)
  have hC : ContinuousAt C p := L.symm.continuous.continuousAt.comp (hE.sub continuousAt_const)
  have hK : Tendsto k (𝓝 p) (𝓝 (0:ℝ × SpaceModel)) := by
    have hk : Tendsto k (𝓝 p) (𝓝 (k p)) := (hL.continuousAt.comp hC).tendsto
    rwa [hK0] at hk
  have hJ : Tendsto j (𝓝 (0:ℝ × SpaceModel)) (𝓝 p) := by
    have hAt : ContinuousAt e.symm (A 0) := by
      rw [hA0]
      exact (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds hz)
    have hj : Tendsto j (𝓝 (0:ℝ × SpaceModel)) (𝓝 (j 0)) := (hAt.comp hA.continuousAt).tendsto
    rwa [hJ0] at hj
  have hKJ : ∀ᶠ q in 𝓝 p, j (k q) = q := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds he] with q hq
    have hT (v : ℝ × SpaceModel) : T (T v) = v := by ext <;> simp [T]
    change e.symm (z+L (T (T (L.symm (e q-z))))) = q
    rw [hT,L.apply_symm_apply,show z+(e q-z) = e q by abel,e.left_inv hq]
  have hMap := other_end_actual_local_room_maps_center_nhds_exact j k 0 p hJ hK hKJ
  have hAC : ∀ᶠ q in 𝓝 (0:ℝ × SpaceModel), A q ∈ e.target := by
    apply hA.continuousAt.tendsto.eventually
    rw [hA0]
    exact (isOpen_extChartAt_target p).mem_nhds hz
  obtain ⟨d,hd,hBd⟩ := Metric.mem_nhds_iff.mp hAC
  have hCont : ContinuousOn j (ball 0 d) :=
    (continuousOn_extChartAt_symm p).comp hA.continuousOn hBd
  have hTendsto : Tendsto T (𝓝 (0:ℝ × SpaceModel)) (𝓝 (0,0)) := by
    have ht : Tendsto T (𝓝 (0:ℝ × SpaceModel)) (𝓝 (T 0)) := hL.continuousAt.tendsto
    rwa [hZ,Prod.zero_eq_mk] at ht
  have hSign : ∀ᶠ q in 𝓝 (0:ℝ × SpaceModel), j q ∈ H.outside ↔ 0 < q.1 := by
    filter_upwards [hTendsto.eventually D.outsideGerm] with q hq
    change j q ∈ H.outside ↔ (T q).1 < D.b (T q).2 at hq
    exact hq.trans (by change D.b q.2-q.1 < D.b q.2 ↔ 0 < q.1; constructor <;> intro h <;> linarith)
  exact other_end_actual_straightened_half_room_pays_connected_refinements H.outside p j
    (ContinuousLinearMap.fst ℝ ℝ SpaceModel) hMap ⟨d,hd,hCont⟩ hSign

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.ordinary_actual_connected_exterior_refinements
