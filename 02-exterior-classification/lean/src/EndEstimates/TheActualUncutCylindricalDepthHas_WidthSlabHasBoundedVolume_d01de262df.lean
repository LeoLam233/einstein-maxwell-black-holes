import C30RSeatSpin.OriginalPhysicalTheSameDeepLogarithmicCollarKeepsItsActualFiveDiracPricesAndItsNativeSmoothDepthR2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric Matrix Tod4 SpinEnd SpinClifford PairedGeometry SwitchedFlux RestHarmonic MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V₃" => SpaceModel
variable {Q:Type*}[TopologicalSpace Q][MeasurableSpace Q][BorelSpace Q][Nonempty Q][SecondCountableTopology Q]

private theorem sameChartQuadraticPC
    (g : Matrix Ix3 Ix3 ℝ) (v : V3) :
    spinPhysicalQuadratic g v=dot3 v (g.mulVec v) := by
  simp only [spinPhysicalQuadratic,dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

private theorem sameCoframeTransposePC (A : Matrix Ix3 Ix3 ℝ) (d w : V3) :
    dot3 (A.transpose.mulVec d) w=dot3 d (A.mulVec w) := by
  simp only [dot3,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_three]
  ring

private theorem sameWrittenDotPC
    (f : SpaceModel→ℝ) (x v : SpaceModel) :
    dot (fun i=>normCutSpatialPartial f x i) v.ofLp=fderiv ℝ f x v := by
  rw [actual_native_spin_dot_as_sum]
  conv_rhs => rw [←sum_smul_endUnitAxis v]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ f x (endUnitAxis i))*v i=v i*(fderiv ℝ f x (endUnitAxis i))
  exact mul_comm _ _

private theorem nativeDirectionalLengthPC (C:ActualSpatialMetricAtlas Q)(F:ActualC30RMarkedSpinLift C)
    (p:Q)(c:V₃→ℝ)(y v:V₃)(hy:y∈(C.chart p).target)(G:ℝ)
    (price:dot (F.nativeScalarGradient p c y) (F.nativeScalarGradient p c y)≤G):
    |fderiv ℝ c y v|≤Real.sqrt G * Real.sqrt (spinPhysicalQuadratic (C.metric p y) v.ofLp):=by
  let P:=F.coframe p y
  let g:=F.nativeScalarGradient p c y
  let d:=normCutSpatialPartial c y
  have gram:P.transpose*P=C.metric p y:=F.coframeMetric p y hy
  have pu:IsUnit P.det:=F.coframe_rank_in_own_target p hy
  have wE:g=(P⁻¹).transpose.mulVec d:=by
    funext i
    unfold g ActualC30RMarkedSpinLift.nativeScalarGradient
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualMarkedFrameRow,Matrix.mulVec,dotProduct,Matrix.transpose_apply,d,normCutSpatialPartial,P]
    exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)
  have todot(v w:Tangent):dot v w=dot3 v w:=by rw [actual_native_spin_dot_as_sum,dot3,Fin.sum_univ_three]
  have pa:dot3 g (P.mulVec v.ofLp)=fderiv ℝ c y v:=by
    rw [wE,sameCoframeTransposePC,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ pu,Matrix.one_mulVec]
    exact (todot d v.ofLp).symm.trans (sameWrittenDotPC c y v)
  have length:sq3 (P.mulVec v.ofLp)=spinPhysicalQuadratic (C.metric p y) v.ofLp:=by
    rw [sq3,sameChartQuadraticPC,←gram,←Matrix.mulVec_mulVec,←sameCoframeTransposePC P.transpose,Matrix.transpose_transpose]
  have small:sq3 g≤G:=(todot g g).symm.le.trans price
  have cauchy:=dotEuclidean_cauchy g (P.mulVec v.ofLp)
  rw [pa] at cauchy
  calc
    |fderiv ℝ c y v| = Real.sqrt ((fderiv ℝ c y v)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (G*spinPhysicalQuadratic (C.metric p y) v.ofLp) := Real.sqrt_le_sqrt (cauchy.trans (by rw [←length]; exact mul_le_mul_of_nonneg_right small (norm_sq3_nonneg _)))
    _ = _ := Real.sqrt_mul ((norm_sq3_nonneg g).trans small) _

def c30rTod6OriginalGaussPathSpeed (C:ActualSpatialMetricAtlas Q)(c:ℝ→Q)(t:ℝ):ℝ:=
  let p:=c t
  let v:=deriv ((C.chart p)∘c) t
  Real.sqrt (spinPhysicalQuadratic (C.metric p (C.chart p p)) v.ofLp)

/-- A bounded-speed parametrization measures the actual attached Gauss metric.
In particular the length of any path to arbitrarily large depth is unbounded.
The finite inner boundary of the open coordinate room is not an escaping end. -/
def C30RTod6EveryEscapingCurveGoesInfinitelyFarInItsOriginalGaussCylinderAndEveryFixedSlabHasBoundedVolume
    (C:ActualSpatialMetricAtlas Q)(U:Set Q)(d:Q→ℝ):Prop:=
  ∃T L:ℝ,0<L ∧
    (∀w:ℝ,∃B:ℝ,0≤B ∧ ∀s≥T,C.volume {q|q∈U ∧ d q∈Icc s (s+w)}≤ENNReal.ofReal B) ∧
    ∀(c:ℝ→Q)(a b:ℝ),a≤b→ContinuousOn c (Icc a b)→
      (∀t∈Icc a b,c t∈U ∧ T≤d (c t))→
      (∀t∈Ioo a b,DifferentiableAt ℝ ((C.chart (c t))∘c) t)→
      IntervalIntegrable (c30rTod6OriginalGaussPathSpeed C c) volume a b→
      |d (c b)-d (c a)|≤L*(∫t in a..b,c30rTod6OriginalGaussPathSpeed C c t)

set_option maxRecDepth 8192 in
theorem c30rTod6_the_actual_smooth_logarithmic_depth_on_the_selected_uncut_Gauss_end_has_infinite_escape_length_and_every_fixed_width_slab_has_bounded_volume
    (C:ActualSpatialMetricAtlas Q)(F:ActualC30RMarkedSpinLift C)(E Z:RestActualSpatialDivergenceField C)(U:Set Q)(Uo:IsOpen U)(d:Q→ℝ)
    (smooth:letI:ChartedSpace V₃ Q:=C.actualSamePhysicalChartedSpace;ContMDiffOn CutModel RModel ∞ d U)
    (price:C30RTod2ActualFiveDiracSlabPrices C F E Z U d):
    C30RTod6EveryEscapingCurveGoesInfinitelyFarInItsOriginalGaussCylinderAndEveryFixedSlabHasBoundedVolume C U d:=by
  classical
  letI:ChartedSpace V₃ Q:=C.actualSamePhysicalChartedSpace
  obtain ⟨T,V,G,_,_,_,Vn,slab,grad⟩:=price
  let L:=1+Real.sqrt G
  have Lp:0<L:=by dsimp [L]; positivity
  refine ⟨T,L,Lp,?_,?_⟩
  · have blocks(n:ℕ):∀s≥T,C.volume {q|q∈U ∧ d q∈Icc s (s+(n:ℝ))}≤ENNReal.ofReal (((n:ℝ)+1)*V):=by
      induction n with
      | zero =>
        intro s hs
        have less:{q|q∈U ∧ d q∈Icc s (s+((0:ℕ):ℝ))}⊆{q|q∈U ∧ d q∈Icc s (s+1)}:=
          fun q hq=>⟨hq.1,hq.2.1,hq.2.2.trans (by norm_num)⟩
        simpa using (measure_mono less).trans (slab s hs)
      | succ n ih =>
        intro s hs
        let A:Set Q:={q|q∈U ∧ d q∈Icc s (s+(n:ℝ))}
        let B:Set Q:={q|q∈U ∧ d q∈Icc (s+(n:ℝ)) (s+(n:ℝ)+1)}
        have cover:{q|q∈U ∧ d q∈Icc s (s+((n+1:ℕ):ℝ))}⊆A∪B:=by
          intro q hq
          by_cases h:d q≤s+(n:ℝ)
          · exact Or.inl ⟨hq.1,hq.2.1,h⟩
          · exact Or.inr ⟨hq.1,le_of_not_ge h,by simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hq.2.2⟩
        have x:(s+(n:ℝ))≥T:=hs.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
        calc
          _ ≤ C.volume A+C.volume B := (measure_mono cover).trans (measure_union_le _ _)
          _ ≤ ENNReal.ofReal (((n:ℝ)+1)*V)+ENNReal.ofReal V := add_le_add (ih s hs) (slab _ x)
          _ = _ := by rw [←ENNReal.ofReal_add (mul_nonneg (by positivity) Vn) Vn];congr 1;push_cast;ring
    intro w
    obtain ⟨n,hn⟩:=exists_nat_gt w
    refine ⟨((n:ℝ)+1)*V,mul_nonneg (by positivity) Vn,?_⟩
    intro s hs
    exact (measure_mono (show {q|q∈U ∧ d q∈Icc s (s+w)}⊆{q|q∈U ∧ d q∈Icc s (s+(n:ℝ))} from fun q hq=>⟨hq.1,hq.2.1,hq.2.2.trans (add_le_add (le_refl s) hn.le)⟩)).trans (blocks n s hs)
  · intro c a b hab sc hi path integ
    let f:=d∘c
    have fc:ContinuousOn f (Icc a b):=smooth.continuousOn.comp sc (fun t h=>(hi t h).1)
    have each(t:ℝ)(ht:t∈Ioo a b):
        DifferentiableAt ℝ f t ∧ ‖deriv f t‖≤L*c30rTod6OriginalGaussPathSpeed C c t:=by
      let p:=c t
      let e:=C.chart p
      let y:=e p
      let v:=deriv (e∘c) t
      have ht':t∈Icc a b:=⟨ht.1.le,ht.2.le⟩
      have hu:p∈U:=(hi t ht').1
      have ps:p∈e.source:=C.memSource p
      have ys:y∈e.target:=e.map_source ps
      have cd:ContinuousAt c t:=(sc t ht').continuousAt (Icc_mem_nhds ht.1 ht.2)
      have germ:(d∘e.symm)∘(e∘c)=ᶠ[𝓝 t] f:=by
        filter_upwards [cd.eventually (e.open_source.mem_nhds ps)] with s h
        change d (e.symm (e (c s)))=d (c s)
        rw [e.left_inv h]
      have hs:ContMDiffWithinAt CutModel RModel ∞ (d∘e.symm) (range CutModel) y:=
        contMDiffAt_iff_source.mp ((smooth p hu).contMDiffAt (Uo.mem_nhds hu))
      have dd:DifferentiableAt ℝ (d∘e.symm) y:=
        (contMDiffAt_iff_contDiffAt.mp (hs.contMDiffAt (by change range (id:V₃→V₃) ∈ 𝓝 y;simp))).differentiableAt (by simp)
      have fd:HasDerivAt f (fderiv ℝ (d∘e.symm) y v) t:=
        (dd.hasFDerivAt.comp_hasDerivAt t (path t ht).hasDerivAt).congr_of_eventuallyEq germ.symm
      have estimate:=nativeDirectionalLengthPC C F p (d∘e.symm) y v ys G (grad p hu (hi t ht').2).1
      refine ⟨fd.differentiableAt,?_⟩
      rw [fd.deriv,Real.norm_eq_abs]
      exact estimate.trans (mul_le_mul_of_nonneg_right (by dsimp [L];linarith) (Real.sqrt_nonneg _))
    have integral:=norm_sub_le_integral_of_norm_deriv_le_of_le hab fc
      (fun t ht=>(each t ht).1.differentiableWithinAt) (Filter.Eventually.of_forall (fun t ht=>(each t ht).2)) (integ.const_mul L)
    simpa only [f,Function.comp_apply,Real.norm_eq_abs,intervalIntegral.integral_const_mul] using integral

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod6_the_actual_smooth_logarithmic_depth_on_the_selected_uncut_Gauss_end_has_infinite_escape_length_and_every_fixed_width_slab_has_bounded_volume
