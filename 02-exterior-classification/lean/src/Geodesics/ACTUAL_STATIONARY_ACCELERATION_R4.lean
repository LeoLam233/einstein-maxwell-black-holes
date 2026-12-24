import GEODESIC_ACTUAL_STATIONARY_ISOMETRY
import GEODESIC_ACTUAL_AF_SPHERE_COEFFICIENT_R2
import GEODESIC_ACTUAL_PARAMETER_JET_R3

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

abbrev framePush (t : ℝ) (p : M) : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  mfderiv STModel STModel (H.flow.eval t) p

theorem framePush_pair (t : ℝ) (p : M) (v w : SpaceTimeModel) :
    H.g (H.flow.eval t p) (H.framePush t p v) (H.framePush t p w) = H.g p v w :=
  ((H.metric_stationary t).2 p v w).symm

theorem framePush_bijective (t : ℝ) (p : M) : Bijective (H.framePush t p) := by
  have hi : Injective (H.framePush t p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply actualLorentz_nondegenerate H.g H.lorentz p v
    intro w
    exact (H.framePush_pair t p w v).symm.trans (by rw [hv];exact map_zero (H.g (H.flow.eval t p) (H.framePush t p w)))
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(H.framePush t p).toLinearMap) rfl).mp hi⟩

theorem framePush_spatial (t : ℝ) {u : SpaceModel} (hu : H.R < ‖u‖) (v : SpaceModel) :
    H.tailSpatial t u v = H.framePush t (H.selectedEnd.ι u) (H.endJ u v) := by
  have hf : MDifferentiableAt STModel STModel (H.flow.eval t) (H.selectedEnd.ι u) :=
    (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  exact mfderiv_comp_apply u hf (H.tailCut_diff hu) v

theorem stationWrite_center (t : ℝ) (p q : M)
    (hq : H.flow.eval t p ∈ (extChartAt STModel q).source) :
    let z := extChartAt STModel p p
    let y := H.flow.eval t p
    let f := H.stationWrite t p q
    WrittenIsometryAt (coordTensor H.g p) (coordTensor H.g q) f z ∧
      f z = extChartAt STModel q y ∧
      ∀ v, fderiv ℝ f z v = chartForward q y (H.framePush t p v) := by
  let e := extChartAt STModel p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hs : H.flow.eval t (e.symm (e p)) ∈ (extChartAt STModel q).source := by
    rw [e.left_inv hp];exact hq
  refine ⟨H.stationWrite_isometry t p q (e.map_source hp) hs,?_,?_⟩
  · exact congrArg (fun r => extChartAt STModel q (H.flow.eval t r)) (e.left_inv hp)
  intro v
  have hinv : chartBackward p p v = v :=
    (congrArg (chartBackward p p) (center_forward p v).symm).trans
      (chartBackward_forward p p hp v)
  let A (r : M) (w : SpaceTimeModel) := chartForward q (H.flow.eval t r) (H.framePush t r w)
  exact (H.stationWrite_derivative t p q (e.map_source hp) hs v).trans
    (congrArg₂ A (e.left_inv hp) hinv)

end
end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

theorem chartNondegenerate (q : M) {y : M} (hy : y ∈ (extChartAt STModel q).source)
    {V W : SpaceTimeModel}
    (h : ∀ u : SpaceTimeModel, chartB (coordTensor H.g q) (extChartAt STModel q y)
        (chartForward q y u) V = chartB (coordTensor H.g q) (extChartAt STModel q y)
        (chartForward q y u) W) : V = W := by
  have h0 : chartBackward q y (V-W) = 0 := by
    apply actualLorentz_nondegenerate H.g H.lorentz y
    intro u
    have h' : chartB (coordTensor H.g q) (extChartAt STModel q y) (chartForward q y u) (V-W) = 0 :=
      by rw [map_sub,h u,sub_self]
    rw [chartB_read_at_source H.g q y hy,chartBackward_forward q y hy] at h'
    exact h'
  have ha := congrArg (chartForward q y) h0
  rw [chartForward_backward q y hy,map_zero] at ha
  exact sub_eq_zero.mp ha

theorem chartPair (q : M) {y : M} (hy : y ∈ (extChartAt STModel q).source)
    (v w : SpaceTimeModel) :
    chartB (coordTensor H.g q) (extChartAt STModel q y) (chartForward q y v) (chartForward q y w) =
    H.g y v w := by
  rw [chartB_read_at_source H.g q y hy]
  exact congrArg₂ (fun u r => H.g y u r) (chartBackward_forward q y hy v) (chartBackward_forward q y hy w)

theorem stationWrite_acceleration (t : ℝ) (p q : M)
    (hq : H.flow.eval t p ∈ (extChartAt STModel q).source) (v a : SpaceTimeModel) :
    let z := extChartAt STModel p p
    let y := H.flow.eval t p
    let f := H.stationWrite t p q
    jetAcceleration (coordTensor H.g q) (f z) (fderiv ℝ f z v)
        (fderiv ℝ (fderiv ℝ f) z v v + fderiv ℝ f z a) =
      chartForward q y (H.framePush t p (jetAcceleration (coordTensor H.g p) z v a)) := by
  let z := extChartAt STModel p p
  let y := H.flow.eval t p
  let f := H.stationWrite t p q
  obtain ⟨F,hz,hJ⟩ := H.stationWrite_center t p q hq
  have hx : z ∈ (extChartAt STModel p).target :=
    (extChartAt STModel p).map_source (mem_extChartAt_source p)
  have hy : f z ∈ (extChartAt STModel q).target := by
    change H.stationWrite t p q (extChartAt STModel p p) ∈ _
    rw [hz]
    exact (extChartAt STModel q).map_source hq
  obtain ⟨hg,hd,_⟩ := actualRegularWrittenMetric H.g H.g_smooth H.lorentz p (Subset.refl _) _ hx
  obtain ⟨hh,he,hs⟩ := actualRegularWrittenMetric H.g H.g_smooth H.lorentz q (Subset.refl _) _ hy
  dsimp only
  apply H.chartNondegenerate q hq
  intro u
  obtain ⟨w,rfl⟩ := (H.framePush_bijective t p).2 u
  have h := F.acceleration_pair hg hd hh he hs w v a
  rw [hJ w] at h
  have h' := h.trans (H.center_metric p w (jetAcceleration (coordTensor H.g p) z v a))
  exact (congrArg (fun r => chartB (coordTensor H.g q) r (chartForward q y (H.framePush t p w))
      (jetAcceleration (coordTensor H.g q) (f z) (fderiv ℝ f z v)
        (fderiv ℝ (fderiv ℝ f) z v v + fderiv ℝ f z a))) hz.symm).trans
    (h'.trans ((H.chartPair q hq (H.framePush t p w)
      (H.framePush t p (jetAcceleration (coordTensor H.g p) z v a))).trans
        (H.framePush_pair t p _ _)).symm)

end
end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S))

structure PhysicalJet2 (p : M) (v W : SpaceTimeModel) (c : ℝ → M) : Prop where
  val : c 0 = p
  cont : ContinuousAt c 0
  read : ∀ q : M, p ∈ (extChartAt STModel q).source →
    ∃ a : SpaceTimeModel,
      ActualJet2 (extChartAt STModel q ∘ c) 0 (chartForward q p v) a ∧
      jetAcceleration (coordTensor H.g q) (extChartAt STModel q p)
        (chartForward q p v) a = chartForward q p W

theorem stationary_center_jet {p : M} {v W a : SpaceTimeModel} {c : ℝ → M}
    (h0 : c 0 = p) (hc : ContinuousAt c 0)
    (h : ActualJet2 (extChartAt STModel p ∘ c) 0 v a)
    (hacc : jetAcceleration (coordTensor H.g p) (extChartAt STModel p p) v a = W)
    (t : ℝ) : H.PhysicalJet2 (H.flow.eval t p)
      (H.framePush t p v) (H.framePush t p W) (H.flow.eval t ∘ c) := by
  refine ⟨congrArg (H.flow.eval t) h0,(H.metric_stationary t).1.continuous.continuousAt.comp hc,?_⟩
  intro q hq
  let f := H.stationWrite t p q
  let e := extChartAt STModel p
  let z := e p
  obtain ⟨F,hz,hJ⟩ := H.stationWrite_center t p q hq
  have he0 : (e ∘ c) 0 = z := congrArg e h0
  have hj : ContDiffAt ℝ (1+1) f ((e ∘ c) 0) := by rw [he0];exact F.smooth
  have he : extChartAt STModel q ∘ (H.flow.eval t ∘ c) =ᶠ[𝓝 0] f ∘ (e ∘ c) := by
    have hpos : c 0 ∈ e.source := h0.symm ▸ mem_extChartAt_source p
    filter_upwards [hc.eventually ((isOpen_extChartAt_source p).eventually_mem hpos)] with s hs
    exact congrArg (fun u => extChartAt STModel q (H.flow.eval t u)) (e.left_inv hs).symm
  have hjet := (h.comp hj).congr he
  rw [he0,hJ v] at hjet
  refine ⟨_,hjet,?_⟩
  have htr := H.stationWrite_acceleration t p q hq v a
  dsimp only at htr
  rw [hz,hJ v,hacc] at htr
  exact htr

theorem framePush_zero (p : M) (w : SpaceTimeModel) : H.framePush 0 p w = w := by
  have h : H.flow.eval 0 = id := funext H.flow.zero
  unfold framePush
  rw [h,mfderiv_id]
  rfl

theorem physicalJet_of_center {p : M} {v W a : SpaceTimeModel} {c : ℝ → M}
    (h0 : c 0 = p) (hc : ContinuousAt c 0)
    (h : ActualJet2 (extChartAt STModel p ∘ c) 0 v a)
    (hacc : jetAcceleration (coordTensor H.g p) (extChartAt STModel p p) v a = W) :
    H.PhysicalJet2 p v W c := by
  have h' := H.stationary_center_jet h0 hc h hacc 0
  rw [H.flow.zero,H.framePush_zero,H.framePush_zero,
    show H.flow.eval 0 ∘ c = c from funext fun _ => H.flow.zero _] at h'
  exact h'

end
end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section

variable {H : ClassificationInput (M:=M) (S:=S)} {R : ℝ}

theorem sphereMotion_physical (hR : H.R < R) (a : ActualEndUnitSphere)
    (t : ℝ) (v : SpaceModel) :
    H.PhysicalJet2 (H.tailSweep (t,R • a.val)) (H.tailSpatial t (R • a.val) v)
      (H.framePush t (H.selectedEnd.ι (R • a.val)) (H.endSphereAcc R a v))
      (H.flow.eval t ∘ (H.selectedEnd.ι ∘ sphereMotion R a v)) := by
  let x := R • a.val
  let p := H.selectedEnd.ι x
  let r := sphereMotion R a v
  let j := H.endMap p
  have hx : H.R < ‖x‖ := hR.trans_eq (H.actualSphereRadius_eq hR a).symm
  have h0 : r 0 = x := sphereMotion_zero R a v
  have hj : ContDiffAt ℝ (1+1) j (r 0) := by
    rw [h0]
    exact H.endMap_smooth p hx (mem_extChartAt_source p)
  have hr : ActualJet2 r 0 v (-(‖v‖^2/R) • a.val) :=
    sphereMotion_twoJet (H.actualSphereRadius_pos hR) a v
  have hjr := hr.comp hj
  rw [h0] at hjr
  have hacc := jetAcceleration_comp (G:=coordTensor H.g p) j x v (-(‖v‖^2/R) • a.val)
  have hjx : fderiv ℝ j x = H.endJ x := H.endJ_center hx
  rw [hjx] at hjr hacc
  conv_rhs at hacc => rw [map_smul,neg_smul,← sub_eq_add_neg]
  have hcont : ContinuousAt (H.selectedEnd.ι ∘ r) 0 := by
    have he : ContinuousAt H.selectedEnd.ι (r 0) := by rw [h0];exact (H.tailCut_diff hx).continuousAt
    exact he.comp hr.first.continuousAt
  have h := H.stationary_center_jet (p:=p) (c:=H.selectedEnd.ι ∘ r)
    (v:=H.endJ x v) (W:=H.endSphereAcc R a v) (congrArg H.selectedEnd.ι h0) hcont hjr hacc t
  rw [H.framePush_spatial t hx]
  exact h

theorem GoodSphere.stationary_boundary_coefficient (h : H.GoodSphere R)
    (a : ActualEndUnitSphere) (t : ℝ) (k : SpaceTimeModel)
    (hk : H.g (H.tailSweep (t,R • a.val)) k k = 0)
    (hn : ∀ w, inner ℝ a.val w = 0 →
      H.g (H.tailSweep (t,R • a.val)) k (H.tailSpatial t (R • a.val) w) = 0)
    (hβ : H.g (H.tailSweep (t,R • a.val)) k (H.tailSpatial t (R • a.val) a.val) ≠ 0)
    (v : SpaceModel) :
    let B := H.g (H.tailSweep (t,R • a.val))
    (B k (H.tailSpatial t (R • a.val) a.val))⁻¹ *
      B k (H.framePush t (H.selectedEnd.ι (R • a.val)) (H.endSphereAcc R a v)) ≤ -(‖v‖^2 / (2*R)) := by
  let x := R • a.val
  let p := H.selectedEnd.ι x
  have hx : H.R < ‖x‖ := h.far.trans_eq (H.actualSphereRadius_eq h.far a).symm
  obtain ⟨l,rfl⟩ := (H.framePush_bijective t p).2 k
  have eq (w : SpaceModel) :
      H.g (H.tailSweep (t,R • a.val)) (H.framePush t p l) (H.tailSpatial t (R • a.val) w) =
        H.g p l (H.endJ x w) := by
    rw [H.framePush_spatial t hx]
    exact H.framePush_pair t p l _
  have h₀ : H.g p l l = 0 := (H.framePush_pair t p l l).symm.trans hk
  have h₁ : ∀ w, inner ℝ a.val w = 0 → H.g p l (H.endJ x w) = 0 :=
    fun w hw => (eq w).symm.trans (hn w hw)
  have h₂ : H.g p l (H.endJ x a.val) ≠ 0 := (eq a.val).symm.trans_ne hβ
  dsimp only
  rw [eq a.val]
  have h₃ : H.g (H.tailSweep (t,R • a.val)) (H.framePush t p l)
      (H.framePush t p (H.endSphereAcc R a v)) = H.g p l (H.endSphereAcc R a v) :=
    H.framePush_pair t p _ _
  rw [h₃]
  exact h.boundary_coefficient a l h₀ h₁ h₂ v

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.framePush_pair
#print axioms EMClassification.ClassificationInput.framePush_bijective
#print axioms EMClassification.ClassificationInput.framePush_spatial
#print axioms EMClassification.ClassificationInput.stationWrite_center
#print axioms EMClassification.ClassificationInput.chartNondegenerate
#print axioms EMClassification.ClassificationInput.chartPair
#print axioms EMClassification.ClassificationInput.stationWrite_acceleration
#print axioms EMClassification.ClassificationInput.stationary_center_jet
#print axioms EMClassification.ClassificationInput.framePush_zero
#print axioms EMClassification.ClassificationInput.physicalJet_of_center
#print axioms EMClassification.ClassificationInput.sphereMotion_physical
#print axioms EMClassification.ClassificationInput.GoodSphere.stationary_boundary_coefficient
