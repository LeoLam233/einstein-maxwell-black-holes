import TOD4_TOD5_S1_ACTUAL_THE_REAL_ORDINARY_HORIZON_RIGIDITY_ROOM_RETAINS_ITS_OWN_FUTURE_VERTICAL_R2
import TOD4_TOD5_S1_ACTUAL_ONE_ORDINARY_TRUE_FACE_GIVES_A_NONCOLLAPSED_EXACT_VISIBLE_INTERVAL_ON_EVERY_SHORTER_NATIVE_PRODUCT
import TOD4_TOD5_S1_ACTUAL_ORIGINAL_AFFINE_NULL_HEIGHT_IS_STRICTLY_INCREASING_IN_ANY_TRUE_FUTURE_TEMPORAL_VERTICAL
import TOD6_HORIZON_ACTUAL_CORNER_SAME_REWRITTEN_HEIGHT_CONORMAL_NULL_R3
import TOD6_HORIZON_ACTUAL_PHYSICAL_GRAPH_FRONTIER_GERM_R2
import NULL_AREA_ACTUAL_VERTICAL_READ_R2

open Set Filter Function Topology Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 4200000 in
/-- The actual ordinary H⁺, as seen in the same arbitrary
future temporal product, supplies one genuine smooth upper
endpoint with the original exterior below it. Its smoothness,
orientation and open-side sign come from the same original
ray-region graph. -/
theorem ClassificationInput.actualS1_original_ordinary_future_sheet_owns_its_true_smooth_upper_height_in_new_future_product
    (H : ClassificationInput (M:=M) (S:=S)) (m : M)
    (hp : m∈H.HplusClosed) (hpI : m∈chronoFuture H.g H.timeDirection H.saturatedEnd)
    (e : SpaceModel×ℝ→SpaceTimeModel) (p : SpaceModel) (a : ℝ) :
    let E := extChartAt STModel m
    let z := E m
    e (p,a)=z → (∀ᶠ w in 𝓝 (p,a),ContDiffAt ℝ ∞ e w) →
    ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) z (fderiv ℝ e (p,a) (0,1)) →
    ∃ (h : SpaceModel→ℝ) (ρ₀ : ℝ),h p=a∧0<ρ₀∧
      ∀ ρ∈Ioc (0:ℝ) ρ₀,∃ r>0,
        let I := Ioo (a-ρ) (a+ρ)
        ContDiffOn ℝ ∞ h (ball p r)∧∀ y∈ball p r,
          h y∈I∧∀ t∈I,E.symm (e (y,t))∈H.outside↔t<h y := by
  intro E z eq S_e future
  obtain ⟨V,_,_,D,DS,old⟩ := H.actualS1_ordinary_future_same_smooth_horizon_box_keeps_its_original_future_vertical hp hpI
  obtain ⟨R,R₀,bs,bRigid⟩ := DS
  have B₀ : (0:SpaceModel)∈ball (0:SpaceModel) R := mem_ball_self R₀
  have bD : DifferentiableAt ℝ D.b 0 := (bs.contDiffAt (isOpen_ball.mem_nhds B₀)).differentiableAt (by simp)
  let J := fluxBoxFrame 1 (by norm_num)
  let A := J.trans D.L
  let q := (p,a)
  have ms : m∈E.source := mem_extChartAt_source m
  have Z : z∈E.target := E.map_source ms
  have Jbase : J (1,0)=eAxis 0 := by
    change fluxBoxFrame 1 (by norm_num) (1,0)=eAxis 0
    rw [fluxBoxFrame_vertical]
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [chronologyFixedTimeVector,eAxis]
    · simp [chronologyFixedTimeVector,eAxis,Fin.succ_ne_zero]
  have Aold : A (1,0)=D.L (eAxis 0) := by
    change D.L (J (1,0))=_
    rw [Jbase]
  have Vread : writtenTime H.timeDirection m z=chartForward m m (H.timeDirection m) := by
    change chartForward m (E.symm (E m)) (H.timeDirection (E.symm (E m)))=_
    rw [E.left_inv ms]
  have W : ChartTimelike (coordTensor H.g m) (writtenTime H.timeDirection m) z (A (1,0)) := by
    constructor
    · rw [Aold,chartB_read_at_source H.g m m ms]
      exact old.1
    · rw [Aold,Vread,chartB_read_at_source H.g m m ms,chartBackward_forward m m ms]
      exact old.2
  have swap : Tendsto (Prod.swap : SpaceModel×ℝ→ℝ×SpaceModel) (𝓝 (0,D.b 0)) (𝓝 0) := by
    rw [D.center]
    have S : ContinuousAt (Prod.swap : SpaceModel×ℝ→ℝ×SpaceModel) (0,0) :=
      (continuous_snd.prodMk continuous_fst).continuousAt
    exact S.tendsto
  have front : ∀ᶠ y : SpaceModel×ℝ in 𝓝 (0,D.b 0),
      E.symm (z+A ((y.2,y.1)-(D.b 0,0)))∈H.HplusClosed↔y.2=D.b y.1 := by
    filter_upwards [swap.eventually D.actual_closed_horizon_same_graph_frontier] with y Y
    change E.symm (z+D.L (J (y.2,y.1)))∈H.HplusClosed↔y.2=D.b y.1 at Y
    rw [D.center,←Prod.zero_eq_mk,sub_zero]
    exact Y
  have Null : let G := coordTensor H.g m
      let L := originalCornerAmbientConormal A (fderiv ℝ D.b 0)
      let k := chartGradient G L z
      chartB G z k k=0 :=
    D.actual_same_rewritten_height_conormal_null ⟨R,R₀,bs,bRigid⟩ m ms A D.b 0 bD front
  let F : SpaceModel×ℝ→ℝ := fun v=>(A.symm (e v-z)).1-D.b ((A.symm (e v-z)).2)
  have X₀ : A.symm (e q-z)=0 := by rw [eq,sub_self,map_zero]
  have F₀ : F q=0 := by
    change (A.symm (e q-z)).1-D.b ((A.symm (e q-z)).2)=0
    rw [X₀,Prod.fst_zero,Prod.snd_zero,D.center,sub_zero]
  have S₀ := S_e.self_of_nhds
  have Xc : ContinuousAt (fun v=>A.symm (e v-z)) q :=
    A.symm.continuous.continuousAt.comp (S₀.continuousAt.sub continuousAt_const)
  have Xt : Tendsto (fun v=>A.symm (e v-z)) (𝓝 q) (𝓝 0) := X₀ ▸ Xc.tendsto
  have Ys : Tendsto (fun v=>(A.symm (e v-z)).2) (𝓝 q) (𝓝 (0:SpaceModel)) :=
    (continuous_snd.continuousAt (x:=(0:ℝ×SpaceModel))).tendsto.comp Xt
  have FS : ∀ᶠ v in 𝓝 q,ContDiffAt ℝ ∞ F v := by
    filter_upwards [S_e,Ys.eventually (isOpen_ball.eventually_mem B₀)] with v ve vy
    have Jd : ContDiffAt ℝ ∞ (fun w=>A.symm (e w-z)) v :=
      A.symm.contDiff.contDiffAt.comp v (ve.sub contDiffAt_const)
    exact Jd.fst.sub ((bs.contDiffAt (isOpen_ball.mem_nhds vy)).comp v Jd.snd)
  have Xz : (A.symm (z-z)).2=0 := by rw [sub_self,map_zero]; rfl
  have FP : 0<fderiv ℝ F q (0,1) := by
    have bDz : DifferentiableAt ℝ D.b (A.symm (z-z)).2 := by rw [Xz]; exact bD
    have P := H.actualS1_written_original_null_height_pulled_to_the_true_temporal_box_is_strictly_increasing
      m A z z Z D.b bDz e q (S₀.differentiableAt (by simp)) eq W
    rw [Xz] at P
    exact P Null future
  let U : Set (SpaceModel×ℝ) := (E.symm∘e) ⁻¹' H.outside
  have side : ∀ᶠ w in 𝓝 q,w∈U↔F w<0 := by
    filter_upwards [Xt.eventually D.outsideGerm] with w U'
    have X : z+A (A.symm (e w-z))=e w := by rw [A.apply_symm_apply]; abel
    change E.symm (z+A (A.symm (e w-z)))∈H.outside↔(A.symm (e w-z)).1<D.b (A.symm (e w-z)).2 at U'
    rw [X] at U'
    exact U'.trans sub_lt_zero.symm
  obtain ⟨h,ρ₀,h₀,ρP,Bld⟩ := actualS1_one_increasing_original_ordinary_face_pays_a_true_open_visible_screen_for_either_actual_side
    U F p a true F₀ FS.self_of_nhds FS FP side
  refine ⟨h,ρ₀,h₀,ρP,?_⟩
  intro ρ ρR
  obtain ⟨r,r₀,hC,P⟩ := Bld ρ ρR
  refine ⟨r,r₀,hC,?_⟩
  intro y Y
  refine ⟨(P y Y).1,fun t T=>?_⟩
  have V' := (P y Y).2.2 t T
  exact V'.trans ⟨And.right,fun L=>⟨T.1,L⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_ordinary_future_sheet_owns_its_true_smooth_upper_height_in_new_future_product
