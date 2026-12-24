import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2
import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actual_local_generator_label_motions_on_a_finite_closed_cover_glue_to_one_action_germ_with_a_uniform_composition_radius_on_the_original_compact_surface
    {X ι:Type*} [TopologicalSpace X] [CompactSpace X] [Finite ι] (C:ι→Set X) (cc:∀i,IsClosed (C i)) (cover:∀x:X,∃i,x∈C i)
    (F:ι→ℝ×X→X) (zero:∀i x,x∈C i→F i (0,x)=x)
    (regular:∀i x,x∈C i→ContinuousAt (F i) (0,x))
    (overlap:∀i j x,x∈C i→x∈C j→∀ᶠ b in 𝓝 ((0:ℝ),x),F i b=F j b)
    (compose:∀i x,x∈C i→∀ᶠ b in 𝓝 (((0:ℝ),(0:ℝ)),x),F i (b.1.1+b.1.2,b.2)=F i (b.1.1,F i (b.1.2,b.2))):
    ∃(P:ℝ×X→X)(δ:ℝ),0<δ ∧ (∀x:X,P (0,x)=x) ∧
      (∀i x,x∈C i→P=ᶠ[𝓝 ((0:ℝ),x)]F i) ∧
      ∀s t:ℝ,|s|<δ→|t|<δ→∀x:X,P (s+t,x)=P (s,P (t,x)):=by
  classical
  let k:=fun x:X=>Classical.choose (cover x)
  have own(x:X):x∈C (k x):=Classical.choose_spec (cover x)
  let P:=fun b:ℝ×X=>F (k b.2) b
  have same(i:ι)(x:X)(xi:x∈C i):P=ᶠ[𝓝 ((0:ℝ),x)]F i:=by
    have one(j:ι):∀ᶠ b in 𝓝 ((0:ℝ),x),b.2∈C j→F j b=F i b:=by
      by_cases xj:x∈C j
      · exact (overlap j i x xj xi).mono (fun _ eq _=>eq)
      · have no:∀ᶠ y in 𝓝 x,y∉C j:=(cc j).isOpen_compl.mem_nhds xj
        exact ((continuous_snd.tendsto ((0:ℝ),x)).eventually no).mono (fun _ n h=>(n h).elim)
    filter_upwards [Filter.eventually_all.mpr one] with b many
    exact many (k b.2) (own b.2)
  have zeroP(x:X):P (0,x)=x:=zero (k x) x (own x)
  let Z:=fun b:(ℝ×ℝ)×X=>(b.1.1+b.1.2,b.2)
  let L:=fun b:(ℝ×ℝ)×X=>(b.1.2,b.2)
  let W:=fun b:(ℝ×ℝ)×X=>(b.1.1,P (b.1.2,b.2))
  have zc:Continuous Z:=(continuous_fst.fst.add continuous_fst.snd).prodMk continuous_snd
  have lc:Continuous L:=continuous_fst.snd.prodMk continuous_snd
  let O:Set ((ℝ×ℝ)×X):={b|P (Z b)=P (W b)}
  have all(x:X):(((0,0):ℝ×ℝ),x)∈interior O:=by
    let i:=k x
    have si:=same i x (own x)
    have pC:ContinuousAt P (0,x):=(regular i x (own x)).congr si.symm
    have z0:Z ((0,0),x)=(0,x):=by dsimp [Z];rw [zero_add]
    have l0:L ((0,0),x)=(0,x):=rfl
    have w0:W ((0,0),x)=(0,x):=Prod.ext rfl (zeroP x)
    have zt:Tendsto Z (𝓝 ((0,0),x)) (𝓝 ((0:ℝ),x)):=z0 ▸ zc.tendsto ((0,0),x)
    have lt:Tendsto L (𝓝 ((0,0),x)) (𝓝 ((0:ℝ),x)):=lc.tendsto ((0,0),x)
    have here:ContinuousAt P (L (((0,0):ℝ×ℝ),x)):=pC
    have pc:ContinuousAt (P ∘ L) (((0,0):ℝ×ℝ),x):=here.comp (f:=L) lc.continuousAt
    have wc:ContinuousAt W ((0,0),x):=continuous_fst.fst.continuousAt.prodMk pc
    have wt:Tendsto W (𝓝 ((0,0),x)) (𝓝 ((0:ℝ),x)):=w0 ▸ wc.tendsto
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [zt.eventually si,lt.eventually si,wt.eventually si,compose i x (own x)] with b zq lq wq op
    change P (Z b)=P (W b)
    rw [zq,wq]
    change F i (b.1.1+b.1.2,b.2)=F i (b.1.1,P (L b))
    rw [lq];exact op
  obtain ⟨δ,pos,room⟩:=horizon_generator_compact_frame_common_open_radius (interior O) isOpen_interior all
  refine ⟨P,δ,pos,zeroP,same,?_⟩
  intro s t hs ht x
  have small:‖((s,t):ℝ×ℝ)‖<δ:=by change max ‖s‖ ‖t‖<δ;exact max_lt_iff.mpr ⟨hs,ht⟩
  have mem:((s,t),x)∈O:=interior_subset (s:=O) (room (s,t) small x)
  exact mem
end
end EMClassification
#print axioms EMClassification.actual_local_generator_label_motions_on_a_finite_closed_cover_glue_to_one_action_germ_with_a_uniform_composition_radius_on_the_original_compact_surface
