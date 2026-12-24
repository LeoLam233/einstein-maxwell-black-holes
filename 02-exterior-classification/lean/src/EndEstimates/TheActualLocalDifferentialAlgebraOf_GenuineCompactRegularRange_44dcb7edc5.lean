import C30RTod6TheSameGenuineMovingChargedGraphAndItsOwnSpatialSlopeTransportAllNativeSpacetimeFieldPricesIntoTheActualConormalAndGramBook
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
/-- A field read on the actual room.  Smoothness is pointwise in the
scale; each spatial derivative has its own eventual uniform bound. -/
def C30RTod6EndFieldJets {ι X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (l:Filter ι)(U K:Set X)(f:ι→X→Y):Prop :=
    (∀t,ContDiffOn ℝ ∞ (f t) U) ∧ C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l f K

namespace C30RTod6EndFieldJets
variable {ι X Y Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {l:Filter ι} {U K:Set X}
private theorem localPairNorm {A B D:Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
    [NormedAddCommGroup B][NormedSpace ℝ B][NormedAddCommGroup D][NormedSpace ℝ D]{k:ℕ}
    (f:ContinuousMultilinearMap ℝ (fun _:Fin k=>A) B)(g:ContinuousMultilinearMap ℝ (fun _:Fin k=>A) D):
    ‖f.prod g‖≤‖f‖+‖g‖:=by
  apply (f.prod g).opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change max ‖f v‖ ‖g v‖≤(‖f‖+‖g‖)*∏a,‖v a‖
  have p:0≤∏a,‖v a‖:=Finset.prod_nonneg (fun _ _=>norm_nonneg _)
  exact max_le ((f.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg g)) p))
    ((g.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg f)) p))
private theorem localPairBounds
    {ι A B D:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup B][NormedSpace ℝ B]
    [NormedAddCommGroup D][NormedSpace ℝ D](l:Filter ι)(U K:Set A)(uo:IsOpen U)(ku:K⊆U)
    (f:ι→A→B)(g:ι→A→D)(fs:∀t,ContDiffOn ℝ ∞ (f t) U)(gs:∀t,ContDiffOn ℝ ∞ (g t) U)
    (bf:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l f K)(bg:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l g K):
    C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l (fun t x=>(f t x,g t x)) K:=by
  intro n
  obtain ⟨b,bp,hb⟩:=bf n
  obtain ⟨c,cp,hc⟩:=bg n
  refine ⟨b+c,add_nonneg bp cp,?_⟩
  filter_upwards [hb,hc] with t fb gc x hx
  rw [iteratedFDeriv_prodMk ((fs t).contDiffAt (uo.mem_nhds (ku hx))) ((gs t).contDiffAt (uo.mem_nhds (ku hx))) (by simp)]
  exact (localPairNorm _ _).trans (add_le_add (fb x hx) (gc x hx))
theorem pair {f:ι→X→Y}{g:ι→X→Z}(hf:C30RTod6EndFieldJets l U K f)
    (hg:C30RTod6EndFieldJets l U K g)(ou:IsOpen U)(ku:K⊆U):
    C30RTod6EndFieldJets l U K (fun t x=>(f t x,g t x)) :=
  ⟨fun t=>(hf.1 t).prodMk (hg.1 t),localPairBounds l U K ou ku f g hf.1 hg.1 hf.2 hg.2⟩
private theorem localEventBounds
    {ι A B D:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup B][NormedSpace ℝ B]
    [NormedAddCommGroup D][NormedSpace ℝ D](l:Filter ι)(U K:Set A)(O T:Set B)(uo:IsOpen U)(oo:IsOpen O)(ku:K⊆U)
    (p:ι→A→B)(f:ι→B→D)(ps:∀t,ContDiffOn ℝ ∞ (p t) U)(fs:∀t,ContDiffOn ℝ ∞ (f t) O)
    (maps:∀t,MapsTo (p t) U O)(live:∀ᶠt in l,MapsTo (p t) K T)
    (inn:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l p K)
    (out:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l f T):
    C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l (fun t=>f t∘p t) K:=by
  classical
  intro n
  choose b bp hb using inn
  choose c cp hc using out
  let B₀:=max 1 (∑i:Fin (n+1),b i)
  let C₀:=∑i:Fin (n+1),c i
  have Bp:(1:ℝ)≤B₀:=le_max_left _ _
  have Cp:0≤C₀:=Finset.sum_nonneg (fun _ _=>cp _)
  have each:∀ᶠt in l,∀j:Fin (n+1),(∀x∈K,‖iteratedFDeriv ℝ j.val (p t) x‖≤B₀) ∧
      (∀y∈T,‖iteratedFDeriv ℝ j.val (f t) y‖≤C₀):=by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [hb j.val,hc j.val] with t it ot
    exact ⟨fun x hx=>(it x hx).trans ((Finset.single_le_sum (fun a _=>bp (a:Fin (n+1)).val) (Finset.mem_univ j)).trans (le_max_right _ _)),
      fun y hy=>(ot y hy).trans (Finset.single_le_sum (fun a _=>cp (a:Fin (n+1)).val) (Finset.mem_univ j))⟩
  refine ⟨(n.factorial:ℝ)*C₀*B₀^n,by positivity,?_⟩
  filter_upwards [each,live] with t all hits x hx
  have xu:=ku hx
  have pu:=maps t xu
  have sx:ContDiffOn ℝ ∞ (f t∘p t) U:=(fs t).comp (ps t) (maps t)
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv uo.uniqueDiffOn ((sx.contDiffAt (uo.mem_nhds xu)).of_le (by simp)) xu]
  apply norm_iteratedFDerivWithin_comp_le (fs t) (ps t) (by simp) oo.uniqueDiffOn uo.uniqueDiffOn (maps t) xu
  · intro j hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv oo.uniqueDiffOn (((fs t).contDiffAt (oo.mem_nhds pu)).of_le (by simp)) pu]
    exact (all ⟨j,Nat.lt_succ_of_le hj⟩).2 _ (hits hx)
  · intro j jp hn
    rw [iteratedFDerivWithin_eq_iteratedFDeriv uo.uniqueDiffOn (((ps t).contDiffAt (uo.mem_nhds xu)).of_le (by simp)) xu]
    exact ((all ⟨j,Nat.lt_succ_of_le hn⟩).1 x hx).trans (by simpa only [pow_one] using (pow_le_pow_right₀ Bp jp))
theorem comp {f:ι→X→Y}{g:ι→Y→Z}{O T:Set Y}
    (hg:C30RTod6EndFieldJets l O T g)(hf:C30RTod6EndFieldJets l U K f)
    (ou:IsOpen U)(oo:IsOpen O)(ku:K⊆U)
    (maps:∀t,MapsTo (f t) U O)(live:∀ᶠt in l,MapsTo (f t) K T):
    C30RTod6EndFieldJets l U K (fun t=>g t∘f t) :=
  ⟨fun t=>(hg.1 t).comp (hf.1 t) (maps t),
    localEventBounds l U K O T ou oo ku f g hf.1 hg.1 maps live hf.2 hg.2⟩

theorem fixed (f:X→Y)(ou:IsOpen U)(kc:IsCompact K)(ku:K⊆U)(sm:ContDiffOn ℝ ∞ f U):
    C30RTod6EndFieldJets l U K (fun _=>f) := by
  refine ⟨fun _=>sm,?_⟩
  intro n
  obtain ⟨b,hb⟩:=kc.bddAbove_image
    ((ContinuousOn.continuousOn_iteratedFDeriv sm ou (by simp : (n:ℕ∞ω)≤∞)).norm.mono ku)
  exact ⟨max 0 b,le_max_left _ _,Eventually.of_forall (fun _ x hx=>(hb (mem_image_of_mem _ hx)).trans (le_max_right _ _))⟩

theorem read {f:ι→X→Y}(hf:C30RTod6EndFieldJets l U K f)(ou:IsOpen U)(ku:K⊆U)
    (g:Y→Z)(O T:Set Y)(oo:IsOpen O)(tc:IsCompact T)(toO:T⊆O)(sm:ContDiffOn ℝ ∞ g O)
    (maps:∀t,MapsTo (f t) U O)(hit:∀ᶠt in l,MapsTo (f t) K T):
    C30RTod6EndFieldJets l U K (fun t=>g∘f t) :=
  (fixed g oo tc toO sm).comp hf ou oo ku maps hit

theorem readAll [ProperSpace Y] {f:ι→X→Y}(hf:C30RTod6EndFieldJets l U K f)
    (ou:IsOpen U)(ku:K⊆U)(g:Y→Z)(gs:ContDiff ℝ ∞ g):
    C30RTod6EndFieldJets l U K (fun t=>g∘f t) := by
  obtain ⟨b,bp,hb⟩:=hf.2 0
  apply hf.read ou ku g Set.univ (Metric.closedBall 0 b) isOpen_univ (isCompact_closedBall _ _)
    (subset_univ _) gs.contDiffOn (fun _ _ _=>mem_univ _)
  filter_upwards [hb] with t ht x hx
  simpa only [mem_closedBall,dist_zero_right,norm_iteratedFDeriv_zero] using ht x hx

theorem add {f g:ι→X→ℝ}(hf:C30RTod6EndFieldJets l U K f)(hg:C30RTod6EndFieldJets l U K g)
    (ou:IsOpen U)(ku:K⊆U):C30RTod6EndFieldJets l U K (fun t x=>f t x+g t x) :=
  (hf.pair hg ou ku).readAll ou ku (fun z:ℝ×ℝ=>z.1+z.2) (contDiff_fst.add contDiff_snd)
theorem sub {f g:ι→X→ℝ}(hf:C30RTod6EndFieldJets l U K f)(hg:C30RTod6EndFieldJets l U K g)
    (ou:IsOpen U)(ku:K⊆U):C30RTod6EndFieldJets l U K (fun t x=>f t x-g t x) :=
  (hf.pair hg ou ku).readAll ou ku (fun z:ℝ×ℝ=>z.1-z.2) (contDiff_fst.sub contDiff_snd)
theorem mul {f g:ι→X→ℝ}(hf:C30RTod6EndFieldJets l U K f)(hg:C30RTod6EndFieldJets l U K g)
    (ou:IsOpen U)(ku:K⊆U):C30RTod6EndFieldJets l U K (fun t x=>f t x*g t x) :=
  (hf.pair hg ou ku).readAll ou ku (fun z:ℝ×ℝ=>z.1*z.2) (contDiff_fst.mul contDiff_snd)
theorem coordDeriv {f:ι→X→ℝ}(hf:C30RTod6EndFieldJets l U K f)(ou:IsOpen U)(ku:K⊆U)(v:X):
    C30RTod6EndFieldJets l U K (fun t x=>fderiv ℝ (f t) x v) := by
  let g:=fun t=>fderiv ℝ (f t)
  have ds:∀t,ContDiffOn ℝ ∞ (g t) U:=fun t=>(hf.1 t).fderiv_of_isOpen ou (by simp)
  refine ⟨fun t=>(ds t).clm_apply contDiffOn_const,?_⟩
  intro n
  obtain ⟨b,bp,hb⟩:=hf.2 (n+1)
  refine ⟨‖v‖*b,mul_nonneg (norm_nonneg _) bp,?_⟩
  filter_upwards [hb] with t ht x hx
  have df:ContDiffAt ℝ ∞ (g t) x:=(ds t).contDiffAt (ou.mem_nhds (ku hx))
  have est:=norm_iteratedFDeriv_clm_apply_const (c:=v) df (by simp : (n:ℕ∞ω)≤∞)
  exact est.trans (mul_le_mul_of_nonneg_left (by simpa only [g,norm_iteratedFDeriv_fderiv] using ht x hx) (norm_nonneg _))

theorem eqOn {f g:ι→X→Y}(hf:C30RTod6EndFieldJets l U K f)(ou:IsOpen U)(ku:K⊆U)
    (eq:∀t,Set.EqOn (g t) (f t) U):C30RTod6EndFieldJets l U K g:=by
  refine ⟨fun t=>(hf.1 t).congr (eq t),?_⟩
  intro n
  obtain ⟨b,bp,hb⟩:=hf.2 n
  refine ⟨b,bp,?_⟩
  filter_upwards [hb] with t ht x hx
  have germ:g t=ᶠ[𝓝 x] f t := by
    filter_upwards [ou.mem_nhds (ku hx)] with y hy
    exact eq t hy
  rw [(germ.iteratedFDeriv ℝ n).eq_of_nhds]
  exact ht x hx

end C30RTod6EndFieldJets
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod6EndFieldJets.read
#print axioms EMClassification.Tod4.C30RTod6EndFieldJets.mul
#print axioms EMClassification.Tod4.C30RTod6EndFieldJets.coordDeriv
