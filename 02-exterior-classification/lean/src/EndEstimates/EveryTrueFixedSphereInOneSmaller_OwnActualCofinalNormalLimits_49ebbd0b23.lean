import C30RTod6EveryActualNormalizedPositiveMeridianCapAlreadyReachesTheMissingRimOnOneWholeTrueAngularNeighbourhood
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap Tod4 ClassificationInput TopologicalSpace Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)

private theorem theFixedActualMeridianCoordinatesReturnTheGivenNormalizedMeasurementHV
 (ε:ℝ)(ep:0<ε)(y:Ω)(x:V):
 c30rTod6TrueNormalizedPositiveMeridianLinear ε ((ε*x 0,(y.1+ε*x 1,y.2+ε*x 2))-(0,y))=x:=by
 apply PiLp.ext;intro i;fin_cases i <;>
   simp [c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',
     mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring

/-- On a genuine fixed physical sphere the same normalized radial/angular
coordinates supply the compact subset needed by the filling-limit theorem.
If every cofinal failing sequence has a subsequence with the claimed lapse,
all sufficiently late fillings satisfy it *simultaneously at every point*
of a closed parameter-angle subwindow. No family of sample points, a second
limit of their normals, or a pre-existing compact subannulus is assumed. -/
theorem c30rTod6_one_smaller_original_parameter_and_angular_window_on_a_fixed_physical_sphere_passes_together_for_all_late_fillings_as_soon_as_each_true_cofinal_sequence_has_its_own_physical_limit
 (ε:ℝ)(ep:0<ε)(y:Ω)(v₀ cap:ℝ)(O:Opens Ω)(yo:y∈O)
 (area:Opens P)(origin:(v₀,y)∈area):
 ∃b>0, closedBall (v₀,y) b⊆(area:Set P) ∧
 ∀(D:Opens V)(s:ℕ→ℝ)(rad:ℝ),rad∈Ioo (0:ℝ) cap→
 let C:=fun p:P=>c30rTod6TrueNormalizedPositiveMeridianLinear ε (p-(0,y))
 let angle:=fun x:V=>(y.1+ε*x 1,y.2+ε*x 2)
 MapsTo C (Ioo (0:ℝ) cap×ˢ(O:Set Ω)) D→
 ∀ok:ℕ→V→Prop,
 (∀f:ℕ→ℕ,(∀j,j≤f j)→∃(d:ℕ→ℕ)(s₀:ℝ),StrictMono d ∧ Tendsto (fun j=>s (f (d j))) atTop (𝓝 s₀) ∧
  ∀T:Set V,IsCompact T→T⊆D→∀x:ℕ→V,(∀j,x j∈T)→
  ∃(l:ℕ→ℕ)(p:V),StrictMono l ∧ p∈T ∧ Tendsto (fun j=>x (l j)) atTop (𝓝 p) ∧
    ((s₀,angle p)∈area→(∀j,ε*(x j) 0=rad)→∀ᶠ j in atTop,ok (f (d (l j))) (x (l j))))→
 ∀ᶠ n in atTop,∀x:V,(s n,angle x)∈closedBall (v₀,y) b→ε*x 0=rad → ok n x:=by
 classical
 let region:Set P:=(area:Set P)∩Prod.snd ⁻¹' (O:Set Ω)
 obtain ⟨a,ap,sub⟩:=Metric.mem_nhds_iff.mp ((area.isOpen.inter (O.isOpen.preimage continuous_snd)).mem_nhds
   (show (v₀,y)∈region from ⟨origin,yo⟩))
 let b:=a/2
 let K:Set P:=closedBall (v₀,y) b
 have fits:K⊆region:=by intro q h;exact sub (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (half_lt_self ap)))
 refine ⟨b,half_pos ap,fun q h=>(fits h).1,?_⟩
 intro D s rad radpos C angle maps ok diagonal
 let imageCut:=fun q:P=>C (rad,q.2)
 let T:=imageCut '' K
 have cc:Continuous C:=(c30rTod6TrueNormalizedPositiveMeridianLinear ε).continuous.comp (continuous_id.sub continuous_const)
 have ci:Continuous imageCut:=cc.comp (continuous_const.prodMk continuous_snd)
 have compact:IsCompact T:=(isCompact_closedBall (v₀,y) b).image ci
 have inside:T⊆D:=by
   rintro _ ⟨q,hq,rfl⟩
   exact maps (show (rad,q.2)∈Ioo (0:ℝ) cap×ˢ(O:Set Ω) from ⟨radpos,(fits hq).2⟩)
 have ac:Continuous angle:=by
   change Continuous (fun x:V=>(y.1+ε*x 1,y.2+ε*x 2))
   exact (continuous_const.add (continuous_const.mul (EuclideanSpace.proj 1:V→L[ℝ]ℝ).continuous)).prodMk
     (continuous_const.add (continuous_const.mul (EuclideanSpace.proj 2:V→L[ℝ]ℝ).continuous))
 by_contra no
 have bad:∀j:ℕ,∃n:ℕ,j≤n ∧ ∃x:V,(s n,angle x)∈K ∧ ε*x 0=rad ∧ ¬ok n x:=by
   intro j;by_contra absent
   apply no
   filter_upwards [eventually_ge_atTop j] with n hn
   intro x hx hx0
   by_contra wrong
   exact absent ⟨n,hn,x,hx,hx0,wrong⟩
 choose f later x mk fixed fails using bad
 obtain ⟨d,s₀,dm,sc,each⟩:=diagonal f later
 let samples:=fun j=>x (d j)
 have allowed(j:ℕ):samples j∈T:=by
   refine ⟨(s (f (d j)),angle (samples j)),mk (d j),?_⟩
   change C (rad,angle (samples j))=samples j
   rw [←fixed (d j)]
   exact theFixedActualMeridianCoordinatesReturnTheGivenNormalizedMeasurementHV ε ep y (samples j)
 obtain ⟨l,p,lm,pk,moving,price⟩:=each T compact inside samples allowed
 have pair:Tendsto (fun j=>(s (f (d (l j))),angle (samples (l j)))) atTop (𝓝 (s₀,angle p)):=
   (sc.comp lm.tendsto_atTop).prodMk_nhds (ac.continuousAt.tendsto.comp moving)
 have limitIn: (s₀,angle p)∈K:=isClosed_closedBall.mem_of_tendsto pair (Filter.Eventually.of_forall (fun j=>mk (d (l j))))
 have original:∀j,ε*(samples j) 0=rad:=fun j=>fixed (d j)
 obtain ⟨j,pass⟩:=(price (fits limitIn).1 original).exists
 exact fails (d (l j)) pass
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_smaller_original_parameter_and_angular_window_on_a_fixed_physical_sphere_passes_together_for_all_late_fillings_as_soon_as_each_true_cofinal_sequence_has_its_own_physical_limit
