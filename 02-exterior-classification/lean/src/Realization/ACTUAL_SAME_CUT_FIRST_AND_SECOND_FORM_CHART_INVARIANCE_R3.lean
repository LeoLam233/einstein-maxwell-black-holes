import TOD6_HORIZON_ACTUAL_FULL_HESSIAN_COMP_CHAIN_R2
import NULL_AREA_STATIONARY_CONNECTION_MAP_R2
import TOD2_NORM_INTRINSIC_SPLIT_R3

/-! The published spatial h and K are exactly the induced metric
and normally paired covariant immersion Hessian. A second order
atlas transition preserves both together with the same normal. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1570000
local notation "E" => SpaceTimeModel

theorem original_cut_secondCoord_reads_paired_immersionSecond
    (G:Cov2) (f:SpaceModel→E) (x:SpaceModel) (n:E) (D:ContDiffAt ℝ (1+1) f x)
    (i j:Ix3) :
    secondCoord G f (fun _=>n) x i j=
      -chartB G (f x) n (immersionSecond G f x (endUnitAxis i) (endUnitAxis j)) := by
  have H (a:Ix4) : embeddingAcceleration G f x i j a=
      immersionSecond G f x (endUnitAxis i) (endUnitAxis j) a := by
    let w:=endUnitAxis j
    let L:=axisRead a
    have F : HasFDerivAt (fun y=>fderiv ℝ f y w)
        ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp x
        (D.fderiv_right_succ.differentiableAt (by decide)).hasFDerivAt
    have D₀ : fderiv ℝ (fun y=>embeddingVelocity f y j a) x (endUnitAxis i)=
        (fderiv ℝ (fderiv ℝ f) x (endUnitAxis i) w) a := by
      have Q := L.hasFDerivAt.comp x F
      change (fderiv ℝ (L∘fun y=>fderiv ℝ f y w) x) (endUnitAxis i)=_
      rw [Q.fderiv]
      rfl
    change (fderiv ℝ (fun y=>embeddingVelocity f y j a) x (endUnitAxis i))+
      (∑ p:Ix4, ∑ q:Ix4,christoffel G (f x) a p q*embeddingVelocity f x i p*embeddingVelocity f x j q)=_
    rw [D₀,immersionSecond_apply]
    change _ = (fderiv ℝ (fderiv ℝ f) x (endUnitAxis i) w) a+
      chartGamma G (f x) (fderiv ℝ f x (endUnitAxis i)) (fderiv ℝ f x w) a
    rw [chartGamma_coord]
    rfl
  unfold secondCoord
  simp_rw [H]
  change -(∑ a:Ix4,∑ b:Ix4,G (f x) a b*n a*(immersionSecond G f x (endUnitAxis i) (endUnitAxis j)) b)=_
  simp only [chartB_eval,mul_assoc]

theorem original_cut_same_chart_isometry_transports_both_fundamental_forms
    (G G':Cov2) (f:SpaceModel→E) (R:E→E) (x:SpaceModel) (n:E)
    (hf:ContDiffAt ℝ (1+1) f x) (Riso:WrittenIsometryAt G G' R (f x))
    (RC:ConnectionMap G G' R (f x))
    (Rall:∀ᶠ y in 𝓝 (f x),DifferentiableAt ℝ R y)
    (fall:∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f y)
    (i j:Ix3) :
    inducedCoord G' (R∘f) x i j=inducedCoord G f x i j∧
    secondCoord G' (R∘f) (fun _=>fderiv ℝ R (f x) n) x i j=secondCoord G f (fun _=>n) x i j := by
  let J:=fderiv ℝ R (f x)
  let D:=fderiv ℝ f x
  have FF : ∀ᶠ y in 𝓝 x,fderiv ℝ (R∘f) y=(fderiv ℝ R (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [hf.continuousAt.tendsto.eventually Rall,fall] with y A B
    exact fderiv_comp y A B
  have DD (u:SpaceModel) : fderiv ℝ (R∘f) x u=J (D u):=
    congrArg (fun L:SpaceModel→L[ℝ]E=>L u) FF.self_of_nhds
  have HH (u v:SpaceModel) :
      immersionSecond G' (R∘f) x u v=J (immersionSecond G f x u v) := by
    rw [immersionSecond_apply,immersionSecond_apply,map_add,DD,DD,
      horizon_actual_full_hessian_comp_chain R f x u v Riso.smooth hf FF]
    have L:=RC (D u) (D v)
    change fderiv ℝ (fderiv ℝ R) (f x) (D u) (D v) +
      chartGamma G' (R (f x)) (J (D u)) (J (D v))=J (chartGamma G (f x) (D u) (D v)) at L
    calc
      _=J (fderiv ℝ (fderiv ℝ f) x u v)+(fderiv ℝ (fderiv ℝ R) (f x) (D u) (D v)+
            chartGamma G' (R (f x)) (J (D u)) (J (D v))):=by abel
      _=_:=congrArg _ L
  constructor
  · have h (g₀:Cov2) (j₀:SpaceModel→E) :
        inducedCoord g₀ j₀ x i j=chartB g₀ (j₀ x) (fderiv ℝ j₀ x (endUnitAxis i))
          (fderiv ℝ j₀ x (endUnitAxis j)) := by
        simp only [inducedCoord,embeddingVelocity,chartB_eval,mul_assoc]
        rfl
    rw [h,h,DD,DD]
    exact Riso.pair _ _
  · rw [original_cut_secondCoord_reads_paired_immersionSecond G' (R∘f) x _ (Riso.smooth.comp x hf),
      original_cut_secondCoord_reads_paired_immersionSecond G f x n hf,HH]
    exact congrArg Neg.neg (Riso.pair _ _)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_cut_secondCoord_reads_paired_immersionSecond
#print axioms EMClassification.ConverseGlue.original_cut_same_chart_isometry_transports_both_fundamental_forms
