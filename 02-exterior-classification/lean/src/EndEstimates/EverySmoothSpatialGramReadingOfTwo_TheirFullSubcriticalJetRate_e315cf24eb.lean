import C30RTod6TheSameGenuineMovingChargedGraphAndItsOwnSpatialSlopeTransportAllNativeSpacetimeFieldPricesIntoTheActualConormalAndGramBook
import C30RTod6EverySmoothPhysicalEndObservableKeepsTheSameRoofRateInEachOfItsSpatialJetsWithOrderDependentScaleThresholds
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

private theorem pairedGramNormOG {A B D:Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
    [NormedAddCommGroup B][NormedSpace ℝ B][NormedAddCommGroup D][NormedSpace ℝ D]{k:ℕ}
    (f:ContinuousMultilinearMap ℝ (fun _:Fin k=>A) B)(g:ContinuousMultilinearMap ℝ (fun _:Fin k=>A) D):
    ‖f.prod g‖≤‖f‖+‖g‖:=by
  apply (f.prod g).opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change max ‖f v‖ ‖g v‖≤(‖f‖+‖g‖)*∏a,‖v a‖
  have p:0≤∏a,‖v a‖:=Finset.prod_nonneg (fun _ _=>norm_nonneg _)
  exact max_le ((f.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg g)) p))
    ((g.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg f)) p))
private theorem pairedGramBoundsOG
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
  exact (pairedGramNormOG _ _).trans (add_le_add (fb x hx) (gc x hx))

/-- A smooth physical reading, compared at two actual bounded primitives,
loses only an arbitrarily small power upon taking any fixed spatial jet.
Both families and the comparison use the very same scale filter. -/
theorem c30rTod6_the_difference_of_two_smooth_readings_on_a_single_bounded_end_primitive_family_has_every_interior_spatial_subcritical_jet
 {ι Z:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z][FiniteDimensional ℝ Z]
 (l:Filter ι)(ε:ι→ℝ)(p q:ι→V→Z)(f:Z→ℝ)(fs:ContDiff ℝ ∞ f)
 (z:V)(r R γ s B:ℝ)(rp:0<r)(rR:r<R)(sg:s<γ)
 (ps:∀t,ContDiffOn ℝ ∞ (p t) (ball z R))(qs:∀t,ContDiffOn ℝ ∞ (q t) (ball z R))
 (pc:∀t x,x∈ball z R→‖p t x‖≤B)(qc:∀t x,x∈ball z R→‖q t x‖≤B)
 (small:∀ᶠt in l,ε t∈Ioc (0:ℝ) 1)
 (zero:∃A≥0,∀ᶠt in l,∀x∈ball z R,‖p t x-q t x‖≤A*(ε t)^γ)
 (jp:∀K:Set V,IsCompact K→K⊆ball z R→C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l p K)
 (jq:∀K:Set V,IsCompact K→K⊆ball z R→C30RTod6EachActualSpatialJetIsEventuallyBoundedOn l q K)
 (k:ℕ):∃C≥0,∀ᶠt in l,∀x∈closedBall z r,
    ‖iteratedFDeriv ℝ k (fun y=>f (p t y)-f (q t y)) x‖≤C*(ε t)^s:=by
 classical
 let K:=closedBall (0:Z) B
 have Kc:IsCompact K:=isCompact_closedBall _ _
 have Kv:Convex ℝ K:=convex_closedBall _ _
 have fp:∀t,MapsTo (p t) (ball z R) K:=fun t x hx=>by simpa only [K,mem_closedBall,dist_zero_right] using pc t x hx
 have fq:∀t,MapsTo (q t) (ball z R) K:=fun t x hx=>by simpa only [K,mem_closedBall,dist_zero_right] using qc t x hx
 obtain ⟨D,bd⟩:=Kc.bddAbove_image (fs.continuous_fderiv (by simp)).norm.continuousOn
 let b:=max 0 D
 have bp:0≤b:=le_max_left _ _
 have M:∀x∈K,‖fderiv ℝ f x‖≤b:=fun y hy=>(bd (mem_image_of_mem _ hy)).trans (le_max_right _ _)
 let F:Z×Z→ℝ:=fun y=>f y.1-f y.2
 have Fs:ContDiff ℝ ∞ F:=(fs.comp contDiff_fst).sub (fs.comp contDiff_snd)
 obtain ⟨A,Ap,ja⟩:=zero
 have value:∃L≥0,∀ᶠt in l,∀x∈ball z R,|F (p t x,q t x)|≤L*(ε t)^γ:=by
   refine ⟨b*A,mul_nonneg bp Ap,?_⟩
   filter_upwards [ja] with t ht y hy
   have c:=Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _=>fs.differentiable (by simp) x) M Kv (fq t hy) (fp t hy)
   change |f (p t y)-f (q t y)|≤_
   rw [←Real.norm_eq_abs]
   exact c.trans ((mul_le_mul_of_nonneg_left (ht y hy) bp).trans_eq (mul_assoc _ _ _).symm)
 apply c30rTod6_the_smooth_real_read_of_a_single_compact_physical_primitive_book_keeps_each_strict_subcritical_rate_in_every_spatial_derivative
   l ε F (fun t x=>(p t x,q t x)) univ (K×ˢK) isOpen_univ (Kc.prod Kc) (subset_univ _) Fs.contDiffOn z r R γ s rp rR sg
   (fun t=>(ps t).prodMk (qs t)) (fun t x hx=>⟨fp t hx,fq t hx⟩) small value _ k
 intro S Sc SU
 exact pairedGramBoundsOG l (ball z R) S isOpen_ball SU p q ps qs (jp S Sc SU) (jq S Sc SU)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_difference_of_two_smooth_readings_on_a_single_bounded_end_primitive_family_has_every_interior_spatial_subcritical_jet
