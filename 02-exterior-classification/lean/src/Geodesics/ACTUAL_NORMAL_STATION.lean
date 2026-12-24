import GEODESIC_ACTUAL_NORMAL_COMPARISON_R3
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2
import CAUSAL_ACTUAL_COVER_TUBE_COMMUNICATION_R3

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {G : Cov2} {O : Set SpaceTimeModel}

theorem TrueGeodesicArc.reverse {c : ℝ → GeodesicState}
    (hc : TrueGeodesicArc G O c (Icc 0 1)) :
    TrueGeodesicArc G O (fun t : ℝ => geodesicStateScale (-1) (c (1-t))) (Icc 0 1) := by
  intro t ht
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  obtain ⟨hm,hd⟩ := hc _ hs
  have ht' : HasDerivAt (fun u : ℝ => 1-u) (-1:ℝ) t :=
    (hasDerivAt_id t).const_sub (1:ℝ)
  have htime : HasDerivAt (fun r : ℝ => c (1-r))
      ((-1:ℝ) • geodesicField G (c (1-t))) t := hd.scomp t ht'
  have hstate := (geodesicStateScale (-1)).hasFDerivAt.comp_hasDerivAt t htime
  refine ⟨hm,?_⟩
  exact (geodesicField_stateScale G (-1) (c (1-t))).symm ▸ hstate

namespace ActualNormalBox
variable {z : SpaceTimeModel} {A : ActualChartIVP G O z} (B : ActualNormalBox A)
    {x y : SpaceTimeModel}

theorem tip_self (hs : RegularSpray G O) (hx : x ∈ Metric.ball z B.r) :
    B.tip x x = 0 := by
  rw [B.tip_eq hs hx hx,B.log_zero hs hx,map_zero]

/-- In a smaller common ball the *terminal* velocities lie inside
the same uniqueness radius as the initial ones, uniformly in both
endpoints. -/
theorem small_tip_ball (hs : RegularSpray G O) :
    ∃ r : ℝ, 0 < r ∧ r < B.r ∧
      ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r, ‖B.tip x y‖ < B.δ := by
  have hz : z ∈ Metric.ball z B.r := Metric.mem_ball_self B.r_pos
  have h : ‖B.tip z z‖ < B.δ := by rw [B.tip_self hs hz,norm_zero];exact B.δ_pos
  have he : ∀ᶠ p : GeodesicState in 𝓝 (z,z), ‖B.tip p.1 p.2‖ < B.δ :=
    (B.tip_continuous hz hz).norm.eventually (gt_mem_nhds h)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min B.r_pos hε)
  obtain ⟨hrB,hrε⟩ := lt_min_iff.mp hr'
  refine ⟨r,hr,hrB,fun x hx y hy => @hsub (x,y) ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt ((Metric.mem_ball.mp hx).trans hrε) ((Metric.mem_ball.mp hy).trans hrε)

theorem reverse_log (hs : RegularSpray G O)
    (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r)
    (ht : ‖B.tip x y‖ < B.δ) :
    B.log y x = -B.tip x y := by
  let c := A.unitArc (x,B.log x y)
  let w := -B.tip x y
  have hw : ‖w‖ < B.δ := by unfold w; rw [norm_neg];exact ht
  have hI : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hc : TrueGeodesicArc G O c (Icc 0 1) := fun _ h => A.unitArc_true (B.log_domain hx hy) _ (hI h)
  let f := fun t : ℝ => geodesicStateScale (-1) (c (1-t))
  have hd : TrueGeodesicArc G O (A.unitArc (y,w)) (Icc 0 1) :=
    fun _ h => A.unitArc_true (B.src _ hy _ hw).2 _ (hI h)
  have he : A.unitArc (y,w) 0 = f 0 := by
    simp only [f,sub_zero,geodesicStateScale_apply,A.unitArc_zero,neg_one_smul]
    exact Prod.ext (B.geodesic_to hx hy).2.1.symm rfl
  have hj := trueGeodesicArc_unique hs hd hc.reverse he (right_mem_Icc.mpr zero_le_one)
  symm
  apply B.velocity_unique hy hw
  rw [← A.unitArc_one (B.src _ hy _ hw).2,hj]
  simp only [sub_self,geodesicStateScale_apply,c,A.unitArc_zero]

theorem world_symm (hs : RegularSpray G O) (hg : RegularWrittenMetric G O)
    (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r)
    (ht : ‖B.tip x y‖ < B.δ) :
    B.world y x = B.world x y := by
  unfold world
  rw [B.reverse_log hs hx hy ht]
  simp only [map_neg,neg_apply,neg_neg]
  exact B.tip_square hg hx hy

end ActualNormalBox
end
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [IsManifold STModel 1 M]

def chartForward (p x : M) : TVec x →L[ℝ] SpaceTimeModel :=
  mfderiv STModel STModel (extChartAt STModel p) x

def chartBackward (p x : M) : SpaceTimeModel →L[ℝ] TVec x :=
  let e := extChartAt STModel p
  mfderiv STModel STModel e.symm (e x)

theorem chartBackward_forward (p x : M) (hx : x ∈ (extChartAt STModel p).source)
    (w : TVec x) : chartBackward p x (chartForward p x w) = w :=
  physicalTangent_chart_right_inverse_at_source p x hx w

theorem chartForward_backward (p x : M) (hx : x ∈ (extChartAt STModel p).source)
    (v : SpaceTimeModel) : chartForward p x (chartBackward p x v) = v := by
  let e := extChartAt STModel p
  apply (actualWrittenInverseDerivative_bijective p (e x) (e.map_source hx)).1
  exact chartBackward_forward p x hx (chartBackward p x v)

omit [IsManifold STModel 1 M] in
theorem chartB_read_at_source (g : MetricField M) (p x : M)
    (hx : x ∈ (extChartAt STModel p).source) (v w : SpaceTimeModel) :
    chartB (coordTensor g p) (extChartAt STModel p x) v w =
      g x (chartBackward p x v) (chartBackward p x w) := by
  let e := extChartAt STModel p
  let F := fun (y : M) => g y (chartBackward p x v) (chartBackward p x w)
  exact (chartB_physical g p (e x) v w).trans (congrArg F (e.left_inv hx))

theorem chartB_read_right (g : MetricField M) (p x : M)
    (hx : x ∈ (extChartAt STModel p).source) (v : SpaceTimeModel) (w : TVec x) :
    chartB (coordTensor g p) (extChartAt STModel p x) v (chartForward p x w) =
      g x (chartBackward p x v) w := by
  rw [chartB_read_at_source g p x hx,chartBackward_forward p x hx]

theorem chartB_read_time (g : MetricField M) (V : (x : M) → TVec x) (p x : M)
    (hx : x ∈ (extChartAt STModel p).source) (v : SpaceTimeModel) :
    let e := extChartAt STModel p
    chartB (coordTensor g p) (e x) v (writtenTime V p (e x)) =
      g x (chartBackward p x v) (V x) := by
  let e := extChartAt STModel p
  let T := fun (y : M) => g y (chartBackward p x v) (V y)
  exact (writtenTime_pair g V p (e x) (e.map_source hx) v).trans (congrArg T (e.left_inv hx))

theorem chartCausal_read (g : MetricField M) (V : (x : M) → TVec x) (p x : M)
    (hx : x ∈ (extChartAt STModel p).source) (v : SpaceTimeModel) :
    ChartCausal (coordTensor g p) (writtenTime V p) (extChartAt STModel p x) v ↔
      FutureCausal g V x (chartBackward p x v) := by
  unfold ChartCausal FutureCausal
  rw [chartB_read_at_source g p x hx,chartB_read_time g V p x hx]

end
end EMClassification

open Set Function Filter
open scoped Topology
namespace EMClassification

theorem actual_open_sheet {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (P : Y → X) (ho : IsOpenMap P)
    (W : Set Y) (hw : IsOpen W) (hin : InjOn P W) (y : Y) :
    ∃ σ : X → Y, ContinuousOn σ (P '' W) ∧ (∀ u ∈ W, σ (P u) = u) ∧
      ∀ x ∈ P '' W, σ x ∈ W ∧ P (σ x) = x := by
  classical
  have hchoose (x : X) : ∃ u, x ∈ P '' W → u ∈ W ∧ P u = x := by
    by_cases h : x ∈ P '' W
    · obtain ⟨v,hv,hv'⟩ := h
      exact ⟨v,fun _ => ⟨hv,hv'⟩⟩
    exact ⟨y,fun hx => False.elim (h hx)⟩
  choose σ hs using hchoose
  have hleft (u : Y) (hu : u ∈ W) : σ (P u) = u := by
    have h := hs (P u) ⟨u,hu,rfl⟩
    exact hin h.1 hu h.2
  refine ⟨σ,?_,hleft,hs⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply tendsto_nhds.mpr
  intro U hU hxU
  have hx' : x ∈ P '' (W ∩ U) := ⟨σ x,⟨(hs x hx).1,hxU⟩,(hs x hx).2⟩
  filter_upwards [(ho _ (hw.inter hU)).mem_nhds hx'] with z hz
  obtain ⟨v,hv,rfl⟩ := hz
  change σ (P v) ∈ U
  rw [hleft v hv.1]
  exact hv.2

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

variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)

abbrev coverPoint (y : actualPathClassCover x0) : M := (actualPathClassProjection x0 y).val

abbrev coverStrict := ActualCoverProjectedChronological H.g H.timeDirection H.outside
    (actualPathClassProjection x0)
abbrev coverReach := ActualCoverProjectedReach H.g H.timeDirection H.outside
    (actualPathClassProjection x0)

theorem coverPoint_continuous : Continuous (H.coverPoint x0) := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  exact continuous_subtype_val.comp (actualPathCoverProjection_continuous x0)

/-- An actual sheet equipped with one physical normal chart. The
chart domain can be larger than the position ball; every radial
geodesic is kept inside the domain on which the inverse lift works. -/
structure NormalStation where
  center : M
  O : Set SpaceTimeModel
  openO : IsOpen O
  sub : O ⊆ (extChartAt STModel center).target
  ivp : ActualChartIVP (coordTensor H.g center) O (extChartAt STModel center center)
  B : ActualNormalBox ivp
  ρ : ℝ
  pos : 0 < ρ
  small : ρ < B.r
  terminal : ∀ x ∈ Metric.ball (extChartAt STModel center center) ρ,
    ∀ y ∈ Metric.ball (extChartAt STModel center center) ρ, ‖B.tip x y‖ < B.δ
  site : Set (actualPathClassCover x0)
  openSite : IsOpen site
  mem : ∀ y ∈ site, H.coverPoint x0 y ∈ (extChartAt STModel center).source ∧
    extChartAt STModel center (H.coverPoint x0 y) ∈ Metric.ball (extChartAt STModel center center) ρ
  strict : ∀ x ∈ site, ∀ y ∈ site,
    H.coverStrict x0 x y ↔ Chronological H.g H.timeDirection (H.coverPoint x0 x) (H.coverPoint x0 y)
  lift : SpaceTimeModel → actualPathClassCover x0
  cont : ContinuousOn lift O
  project : ∀ z ∈ O, H.coverPoint x0 (lift z) = (extChartAt STModel center).symm z
  back : ∀ y ∈ site, lift (extChartAt STModel center (H.coverPoint x0 y)) = y

theorem normalStation_exists (u : actualPathClassCover x0) :
    ∃ D : H.NormalStation x0, u ∈ D.site := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let P := H.coverPoint x0
  let p := P u
  let e := extChartAt STModel p
  let z := e p
  obtain ⟨W,hW,hu,hr⟩ := H.actualCover_strictLocalRead x0 u
  obtain ⟨A,hA,he⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp
    (actualPathCoverProjection_isLocalHomeomorph x0) u
  let V := W ∩ interior A
  have hV : IsOpen V := hW.inter isOpen_interior
  have huV : u ∈ V := ⟨hu,mem_interior_iff_mem_nhds.mpr hA⟩
  have hin : InjOn P V := by
    intro a ha b hb h
    have h' : (⟨a,interior_subset ha.2⟩ : A) = ⟨b,interior_subset hb.2⟩ := he.injective (Subtype.ext h)
    exact congrArg Subtype.val h'
  have hp : IsOpenMap P := H.actualCover_open_projection x0
  obtain ⟨σ,hσ,hσl,hσr⟩ := actual_open_sheet P hp V hV hin u
  let O := e.target ∩ e.symm ⁻¹' (P '' V)
  have ho : IsOpen O := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) (hp _ hV)
  have hsub : O ⊆ e.target := inter_subset_left
  have hps : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ O := ⟨e.map_source hps,u,huV,(e.left_inv hps).symm⟩
  obtain ⟨ivp⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p O ho hsub z hz
  obtain ⟨B⟩ := ivp.normalBox_exists
  obtain ⟨ρ,hρ,hρ',ht⟩ := B.small_tip_ball (actualWritten_regularSpray H.g H.g_smooth H.lorentz p hsub)
  let U := e.source ∩ e ⁻¹' Metric.ball z ρ
  have hU : IsOpen U := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball
  let Y := V ∩ P ⁻¹' U
  have hY : IsOpen Y := hV.inter (hU.preimage (H.coverPoint_continuous x0))
  have huY : u ∈ Y := ⟨huV,hps,Metric.mem_ball_self hρ⟩
  have hcont : ContinuousOn (σ ∘ e.symm) O :=
    hσ.comp ((continuousOn_extChartAt_symm p).mono hsub) (fun _ h => h.2)
  have hback (a) (ha : a ∈ Y) : (σ ∘ e.symm) (e (P a)) = a := by
    rw [Function.comp_apply,e.left_inv ha.2.1]
    exact hσl a ha.1
  exact ⟨⟨p,O,ho,hsub,ivp,B,ρ,hρ,hρ',ht,Y,hY,fun _ h => h.2,
    fun x hx y hy => hr x hx.1.1 y hy.1.1,σ ∘ e.symm,hcont,fun _ h => (hσr _ h.2).2,hback⟩,huY⟩

end ClassificationInput
end EMClassification
#print axioms EMClassification.TrueGeodesicArc.reverse
#print axioms EMClassification.ActualNormalBox.tip_self
#print axioms EMClassification.ActualNormalBox.small_tip_ball
#print axioms EMClassification.ActualNormalBox.reverse_log
#print axioms EMClassification.ActualNormalBox.world_symm
#print axioms EMClassification.chartBackward_forward
#print axioms EMClassification.chartForward_backward
#print axioms EMClassification.chartB_read_at_source
#print axioms EMClassification.chartB_read_right
#print axioms EMClassification.chartB_read_time
#print axioms EMClassification.chartCausal_read
#print axioms EMClassification.actual_open_sheet
#print axioms EMClassification.ClassificationInput.coverPoint_continuous
#print axioms EMClassification.ClassificationInput.normalStation_exists
