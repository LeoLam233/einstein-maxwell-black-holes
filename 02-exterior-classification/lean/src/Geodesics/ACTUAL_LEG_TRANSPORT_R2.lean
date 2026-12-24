import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import GEODESIC_ACTUAL_CONNECTOR_SECOND_JETS
import GEODESIC_ACTUAL_SPHERE_SCREEN_R2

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

namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

abbrev vel (s : ℝ) := (L.arc s).2
abbrev bm (s : ℝ) := chartB L.D.G (L.path s)
abbrev srcWrite : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  chartForward L.D.center (H.coverPoint x0 x)
abbrev dstWrite : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  chartForward L.D.center (H.coverPoint x0 y)
abbrev dstRead : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  chartBackward L.D.center (H.coverPoint x0 y)

theorem src_vel : L.srcWrite L.k0 = L.vel 0 := by
  rw [vel,L.arc_zero]
  exact chartForward_backward L.D.center _ (L.D.at_source L.src) L.v0

theorem dst_vel : L.dstWrite L.k1 = L.vel 1 :=
  chartForward_backward L.D.center _ (L.D.at_source L.dst) L.v1

theorem dst_eq (V : SpaceTimeModel) : L.dstWrite (L.dstRead V) = V :=
  chartForward_backward L.D.center _ (L.D.at_source L.dst) V

theorem src_pair (v w : SpaceTimeModel) :
    L.bm 0 (L.srcWrite v) (L.srcWrite w) = H.g (H.coverPoint x0 x) v w := by
  rw [bm,L.path_zero]
  exact H.chartPair L.D.center (L.D.at_source L.src) _ _

theorem dst_pair (v w : SpaceTimeModel) :
    L.bm 1 (L.dstWrite v) (L.dstWrite w) = H.g (H.coverPoint x0 y) v w := by
  rw [bm,L.path_one]
  exact H.chartPair L.D.center (L.D.at_source L.dst) _ _

theorem src_pair_k (v : SpaceTimeModel) :
    L.bm 0 (L.vel 0) (L.srcWrite v) = H.g (H.coverPoint x0 x) L.k0 v :=
  L.src_vel ▸ L.src_pair L.k0 v

theorem dst_pair_k (v : SpaceTimeModel) :
    L.bm 1 (L.vel 1) (L.dstWrite v) = H.g (H.coverPoint x0 y) L.k1 v :=
  L.dst_vel ▸ L.dst_pair L.k1 v

theorem bm_symm (t : ℝ) (v w : SpaceTimeModel) : L.bm t v w = L.bm t w v :=
  chartB_symm H.g H.lorentz _ _ _ _

theorem parallel_section (v : SpaceTimeModel) :
    ∃ U : ℝ → SpaceTimeModel, U 0 = L.srcWrite v ∧ ParallelAlong L.D.G L.arc U :=
  L.arc_true.parallel_exists
    ((actualChartGamma_smooth H.g H.g_smooth H.lorentz L.D.center).continuousOn.mono L.D.sub) _

theorem pair_parallel {U V : ℝ → SpaceTimeModel}
    (hU : ParallelAlong L.D.G L.arc U) (hV : ParallelAlong L.D.G L.arc V)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    L.bm t (U t) (V t) = L.bm 0 (U 0) (V 0) :=
  L.arc_true.parallel_pairing L.D.cone.metric (coordTensor_symm H.g H.lorentz _) hU hV ht

theorem transport_screen {X Y : SpaceTimeModel}
    (h : LightScreen (H.g (H.coverPoint x0 x)) L.k0 X Y) :
    ∃ U V : ℝ → SpaceTimeModel, U 0 = L.srcWrite X ∧ V 0 = L.srcWrite Y ∧
      ParallelAlong L.D.G L.arc U ∧ ParallelAlong L.D.G L.arc V ∧
      (∀ t ∈ Icc (0:ℝ) 1, LightScreen (L.bm t) (L.vel t) (U t) (V t)) ∧
      LightScreen (H.g (H.coverPoint x0 y)) L.k1 (L.dstRead (U 1)) (L.dstRead (V 1)) := by
  obtain ⟨U,hX,hU⟩ := L.parallel_section X
  obtain ⟨V,hY,hV⟩ := L.parallel_section Y
  have hk : ParallelAlong L.D.G L.arc L.vel := L.arc_true.velocity_parallel
  have hS (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      LightScreen (L.bm t) (L.vel t) (U t) (V t) := by
    constructor
    · rw [L.pair_parallel hk hU t ht,hX,L.src_pair_k];exact h.kX
    · rw [L.pair_parallel hk hV t ht,hY,L.src_pair_k];exact h.kY
    · rw [L.pair_parallel hU hU t ht,hX,L.src_pair];exact h.XX
    · rw [L.pair_parallel hV hV t ht,hY,L.src_pair];exact h.YY
    · rw [L.pair_parallel hU hV t ht,hX,hY,L.src_pair];exact h.XY
  refine ⟨U,V,hX,hY,hU,hV,hS,?_⟩
  have he := hS 1 (right_mem_Icc.mpr zero_le_one)
  constructor
  · refine (L.dst_pair_k (L.dstRead (U 1))).symm.trans ?_
    rw [L.dst_eq,he.kX]
  · refine (L.dst_pair_k (L.dstRead (V 1))).symm.trans ?_
    rw [L.dst_eq,he.kY]
  · refine (L.dst_pair (L.dstRead (U 1)) (L.dstRead (U 1))).symm.trans ?_
    rw [L.dst_eq,he.XX]
  · refine (L.dst_pair (L.dstRead (V 1)) (L.dstRead (V 1))).symm.trans ?_
    rw [L.dst_eq,he.YY]
  · refine (L.dst_pair (L.dstRead (U 1)) (L.dstRead (V 1))).symm.trans ?_
    rw [L.dst_eq,L.dst_eq,he.XY]

/-- Correction linear in the local affine parameter. -/
def shift (U : ℝ → SpaceTimeModel) (r : ℝ) (t : ℝ) := U t + (r*t) • L.vel t

theorem shift_zero (U : ℝ → SpaceTimeModel) (r : ℝ) : L.shift U r 0 = U 0 := by
  rw [shift,mul_zero,zero_smul,add_zero]

theorem shift_one (U : ℝ → SpaceTimeModel) (r : ℝ) :
    L.shift U r 1 = L.dstWrite (L.dstRead (U 1) + r • (show SpaceTimeModel from L.k1)) := by
  rw [shift,mul_one,map_add,map_smul,L.dst_eq,L.dst_vel]

theorem shift_deriv {U : ℝ → SpaceTimeModel} (hU : ParallelAlong L.D.G L.arc U)
    (r t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    CovDerivAt L.D.G L.arc (L.shift U r) (r • L.vel t) t := by
  have hk : ParallelAlong L.D.G L.arc L.vel := L.arc_true.velocity_parallel
  have hs : HasDerivAt (fun a : ℝ => r*a) r t := by simpa using (hasDerivAt_id' t).const_mul r
  have hu := hU t ht
  have hv := hk t ht
  unfold CovDerivAt at hu hv ⊢
  have hd := hu.add (hs.smul hv)
  change HasDerivAt (L.shift U r) _ t at hd
  convert hd using 1
  rw [shift,map_add,map_smul,smul_sub,smul_zero]
  abel

end NormalLeg
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.src_vel
#print axioms EMClassification.ClassificationInput.NormalLeg.dst_vel
#print axioms EMClassification.ClassificationInput.NormalLeg.dst_eq
#print axioms EMClassification.ClassificationInput.NormalLeg.src_pair
#print axioms EMClassification.ClassificationInput.NormalLeg.dst_pair
#print axioms EMClassification.ClassificationInput.NormalLeg.src_pair_k
#print axioms EMClassification.ClassificationInput.NormalLeg.dst_pair_k
#print axioms EMClassification.ClassificationInput.NormalLeg.bm_symm
#print axioms EMClassification.ClassificationInput.NormalLeg.parallel_section
#print axioms EMClassification.ClassificationInput.NormalLeg.pair_parallel
#print axioms EMClassification.ClassificationInput.NormalLeg.transport_screen
#print axioms EMClassification.ClassificationInput.NormalLeg.shift_zero
#print axioms EMClassification.ClassificationInput.NormalLeg.shift_one
#print axioms EMClassification.ClassificationInput.NormalLeg.shift_deriv
