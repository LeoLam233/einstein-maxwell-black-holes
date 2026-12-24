import C30RTod6TheGenuineWrittenMetricAndItsSixteenOrdinaryJetsGiveAllOriginalNonstationaryCoefficientPricesOnEachCompactFullJetChamber
import C30RTod6EachTruePositiveKillingLapseOfTheSamePhysicalConormalHasAllItsSubcriticalSpatialDerivativesWithoutAnInverseLapsePrice
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "M4" => Matrix Ix4 Ix4 ℝ

/-- Bounds are order-by-order on the original scale filter. -/
def C30RTod6EachActualSpatialJetIsEventuallyBoundedOn
    {ι A B:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup B][NormedSpace ℝ B]
    (l:Filter ι)(f:ι→A→B)(K:Set A):Prop:=
    ∀n:ℕ,∃b≥0,∀ᶠt in l,∀x∈K,‖iteratedFDeriv ℝ n (f t) x‖≤b

private theorem coherentPairOpNorm6 {A B D:Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
    [NormedAddCommGroup B][NormedSpace ℝ B][NormedAddCommGroup D][NormedSpace ℝ D]{k:ℕ}
    (f:ContinuousMultilinearMap ℝ (fun _:Fin k=>A) B)(g:ContinuousMultilinearMap ℝ (fun _:Fin k=>A) D):
    ‖f.prod g‖≤‖f‖+‖g‖:=by
  apply (f.prod g).opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change max ‖f v‖ ‖g v‖≤(‖f‖+‖g‖)*∏a,‖v a‖
  have p:0≤∏a,‖v a‖:=Finset.prod_nonneg (fun _ _=>norm_nonneg _)
  exact max_le ((f.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg g)) p))
    ((g.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg f)) p))
private theorem unchangedPairPrice6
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
  exact (coherentPairOpNorm6 _ _).trans (add_le_add (fb x hx) (gc x hx))

private theorem trueLinearSpatialReading6
    {ι A B D:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup B][NormedSpace ℝ B]
    [NormedAddCommGroup D][NormedSpace ℝ D](l:Filter ι)(U K:Set A)(uo:IsOpen U)(ku:K⊆U)
    (L:B→L[ℝ]D)(f:ι→A→B)(fs:∀t,ContDiffOn ℝ ∞ (f t) U)(bf:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l f K):
    C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l (fun t=>L∘f t) K:=by
  intro n
  obtain ⟨b,bp,hb⟩:=bf n
  refine ⟨‖L‖*b,mul_nonneg (norm_nonneg _) bp,?_⟩
  filter_upwards [hb] with t ft x hx
  rw [L.iteratedFDeriv_comp_left ((fs t).contDiffAt (uo.mem_nhds (ku hx))) (by simp : (n:ℕ∞ω)≤∞)]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) bp)
  intro v
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ n (f t) x).le_of_opNorm_le (ft x hx) v) (norm_nonneg _)).trans_eq (by ring))

private theorem trueMovingEventRead6
    {ι A B D:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup B][NormedSpace ℝ B]
    [NormedAddCommGroup D][NormedSpace ℝ D](l:Filter ι)(U K:Set A)(O T:Set B)(uo:IsOpen U)(oo:IsOpen O)(ku:K⊆U)
    (p:ι→A→B)(f:ι→B→D)(ps:∀t,ContDiffOn ℝ ∞ (p t) U)(fs:∀t,ContDiffOn ℝ ∞ (f t) O)
    (maps:∀t,MapsTo (p t) U O)(live:∀t,MapsTo (p t) K T)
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
  filter_upwards [each] with t all x hx
  have xu:=ku hx
  have pu:=maps t xu
  have sx:ContDiffOn ℝ ∞ (f t∘p t) U:=(fs t).comp (ps t) (maps t)
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv uo.uniqueDiffOn ((sx.contDiffAt (uo.mem_nhds xu)).of_le (by simp)) xu]
  apply norm_iteratedFDerivWithin_comp_le (fs t) (ps t) (by simp) oo.uniqueDiffOn uo.uniqueDiffOn (maps t) xu
  · intro j hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv oo.uniqueDiffOn (((fs t).contDiffAt (oo.mem_nhds pu)).of_le (by simp)) pu]
    exact (all ⟨j,Nat.lt_succ_of_le hj⟩).2 _ (live t hx)
  · intro j jp hn
    rw [iteratedFDerivWithin_eq_iteratedFDeriv uo.uniqueDiffOn (((ps t).contDiffAt (uo.mem_nhds xu)).of_le (by simp)) xu]
    exact ((all ⟨j,Nat.lt_succ_of_le hn⟩).1 x hx).trans (by simpa only [pow_one] using (pow_le_pow_right₀ Bp jp))

/-- Evaluate the actual spacetime metric, stationary column and Ernst
weight on the changing maximal graph, and add its own spatial gradient.
All estimates concern this evaluation, not a frozen zero-time slice.
Only derivatives in the physical variables are used. -/
theorem c30rTod6_the_actual_Killing_conormal_book_of_a_moving_charged_end_graph_has_all_its_uniform_spatial_jets_from_the_ambient_fields_and_the_same_roof
    {ι:Type*}(l:Filter ι)(u:ι→V→ℝ)(G:ι→E→M4)(T:ι→E→E)(weight:ι→E→ℝ)
    (U:Set V)(O A:Set E)(uo:IsOpen U)(oo:IsOpen O)(aO:A⊆O)
    (us:∀t,ContDiffOn ℝ ∞ (u t) U)(gs:∀t,ContDiffOn ℝ ∞ (G t) O)
    (ts:∀t,ContDiffOn ℝ ∞ (T t) O)(as₀:∀t,ContDiffOn ℝ ∞ (weight t) O)
    (live:∀t,MapsTo (actualGraphTiltedRepackImmersion (u t)) U A)
    (roof:∀K:Set V,IsCompact K→K⊆U→C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l u K)
    (gp:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l G A)
    (tp:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l T A)
    (ap:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l weight A):
    let ev:=fun t=>actualGraphTiltedRepackImmersion (u t)
    let slope:=fun t x=>(actualGraphFullJetDisplay (u t) x).2.2
    let B:=fun t x=>((G t (ev t x),slope t x),(T t (ev t x),weight t (ev t x)))
    (∀t,ContDiffOn ℝ ∞ (B t) U) ∧ ∀K:Set V,IsCompact K→K⊆U→C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l B K:=by
  classical
  intro ev slope B
  let R:ℝ×V→L[ℝ]E:=actualAxisRepack.symm.toContinuousLinearMap
  have es(t:ι):ContDiffOn ℝ ∞ (ev t) U:=R.contDiff.comp_contDiffOn ((us t).prodMk contDiff_id.contDiffOn)
  have eu(t:ι):MapsTo (ev t) U O:=fun _ hx=>aO (live t hx)
  have ds(t:ι):ContDiffOn ℝ ∞ (fderiv ℝ (u t)) U:=(us t).fderiv_of_isOpen uo (by simp)
  have ps(t:ι):ContDiffOn ℝ ∞ (slope t) U:=actualGraphWrittenDualCLM.contDiff.comp_contDiffOn (ds t)
  have ag(t:ι):ContDiffOn ℝ ∞ (G t∘ev t) U:=(gs t).comp (es t) (eu t)
  have at₁(t:ι):ContDiffOn ℝ ∞ (T t∘ev t) U:=(ts t).comp (es t) (eu t)
  have aw(t:ι):ContDiffOn ℝ ∞ (weight t∘ev t) U:=(as₀ t).comp (es t) (eu t)
  refine ⟨fun t=>((ag t).prodMk (ps t)).prodMk ((at₁ t).prodMk (aw t)),?_⟩
  intro K Kc KU
  have idP:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l (fun _=>id:ι→V→V) K:=by
    intro n
    obtain ⟨b,hb⟩:=Kc.bddAbove_image ((ContinuousOn.continuousOn_iteratedFDeriv (contDiff_id.contDiffOn (s:=U) : ContDiffOn ℝ ∞ (id:V→V) U) uo (by simp : (n:ℕ∞ω)≤∞)).norm.mono KU)
    exact ⟨max 0 b,le_max_left _ _,Eventually.of_forall (fun _ x hx=>(hb (mem_image_of_mem _ hx)).trans (le_max_right _ _))⟩
  have lower:=roof K Kc KU
  have joint:=unchangedPairPrice6 l U K uo KU u (fun _=>id) us (fun _=>contDiff_id.contDiffOn) lower idP
  have evP:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l ev K:=
      trueLinearSpatialReading6 l U K uo KU R _ (fun t=>(us t).prodMk contDiff_id.contDiffOn) joint
  have derivP:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l (fun t=>fderiv ℝ (u t)) K:=by
    intro n
    obtain ⟨b,bp,hb⟩:=lower (n+1)
    exact ⟨b,bp,hb.mono (fun t h x hx=>by rw [norm_iteratedFDeriv_fderiv];exact h x hx)⟩
  have sp:C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l slope K:=
    trueLinearSpatialReading6 l U K uo KU actualGraphWrittenDualCLM _ ds derivP
  have kv(t:ι):MapsTo (ev t) K A:=fun _ hx=>live t (KU hx)
  have bg:=trueMovingEventRead6 l U K O A uo oo KU ev G es gs eu kv evP gp
  have bt:=trueMovingEventRead6 l U K O A uo oo KU ev T es ts eu kv evP tp
  have ba:=trueMovingEventRead6 l U K O A uo oo KU ev weight es as₀ eu kv evP ap
  exact unchangedPairPrice6 l U K uo KU _ _ (fun t=>(ag t).prodMk (ps t)) (fun t=>(at₁ t).prodMk (aw t))
     (unchangedPairPrice6 l U K uo KU _ _ ag ps bg sp) (unchangedPairPrice6 l U K uo KU _ _ at₁ aw bt ba)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_Killing_conormal_book_of_a_moving_charged_end_graph_has_all_its_uniform_spatial_jets_from_the_ambient_fields_and_the_same_roof
