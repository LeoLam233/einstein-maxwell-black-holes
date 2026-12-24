import integration_tod3.StationaryActualGlobalThetaContraction
import integration_tod3.StationaryActualBasicGaugeComposition
import integration_tod3.StationarySourceCovariance

/-! Gauge changes of the original local stationary transformation.
Only closedness of the difference, not exactness on the whole DOC, is
used. The time translation is obtained by local integration. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

def c30rGaugeOne (v : V4) : SpaceTimeModel→L[ℝ] ℝ := ∑ i, v i • axisRead i

theorem c30rGaugeOne_axis (v : V4) (j : Ix4) : c30rGaugeOne v (eAxis j)=v j := by
  simp only [c30rGaugeOne,sum_apply,smul_apply,smul_eq_mul]
  change ∑ i, v i * (if i=j then 1 else 0)=v j
  simp

theorem c30rOverlapPotential
    (U : Set SpaceTimeModel) (O : IsOpen U) (C : Convex ℝ U) (x₀ : SpaceTimeModel) (xU : x₀∈U)
    (w v : SpaceTimeModel→V4)
    (ws : ∀ i,ContDiffOn ℝ ∞ (fun x=>w x i) U) (vs : ∀ i,ContDiffOn ℝ ∞ (fun x=>v x i) U)
    (clock : ∀ x∈U,v x 0=w x 0)
    (curl : ∀ x∈U,dOne (dChartOne (fun z=>realToComplexSlot (v z)) x)=
                    dOne (dChartOne (fun z=>realToComplexSlot (w z)) x)) :
    ∃ ζ : SpaceTimeModel→ℝ, ζ x₀=0 ∧ ContDiffOn ℝ ∞ ζ U ∧
      translationInvariantOn (eAxis 0) ζ U ∧
      ∀ x∈U,HasFDerivAt ζ (c30rGaugeOne (v x-w x)) x := by
  let B (x : SpaceTimeModel) := c30rGaugeOne (v x-w x)
  have db (x : SpaceTimeModel) (hx : x∈U) : DifferentiableAt ℝ B x := by
    apply DifferentiableAt.fun_sum
    intro i hi
    exact ((((vs i).sub (ws i) x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)).smul_const (axisRead i)
  have d (w' : SpaceTimeModel→V4) (hr : ∀ i,ContDiffOn ℝ ∞ (fun x=>w' x i) U)
      (x : SpaceTimeModel) (hx : x∈U) (i : Ix4) : DifferentiableAt ℝ (fun y=>w' y i) x :=
    ((hr i x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have partialB (x : SpaceTimeModel) (hx : x∈U) (i j : Ix4) :
      chartPartial (fun y=>B y (eAxis j)) x i=
      chartPartial (fun y=>v y j) x i-chartPartial (fun y=>w y j) x i := by
    simp only [B,c30rGaugeOne_axis,Pi.sub_apply,chartPartial]
    exact congrArg (fun L : SpaceTimeModel→L[ℝ] ℝ=>L (eAxis i))
      ((d v vs x hx j).hasFDerivAt.sub (d w ws x hx j).hasFDerivAt).fderiv
  have alg (x : SpaceTimeModel) (hx : x∈U) (i j : Ix4) :
      chartPartial (fun y=>B y (eAxis j)) x i=chartPartial (fun y=>B y (eAxis i)) x j := by
    have h := congrArg (fun K : Two=>K i j) (curl x hx)
    change dOne _ i j=dOne _ i j at h
    rw [actual_realEmb_exterior v x (d v vs x hx),actual_realEmb_exterior w x (d w ws x hx)] at h
    have h' := Complex.ofReal_injective h
    change chartPartial (fun y=>v y j) x i-chartPartial (fun y=>v y i) x j=
      chartPartial (fun y=>w y j) x i-chartPartial (fun y=>w y i) x j at h'
    rw [partialB x hx,partialB x hx]
    linarith
  obtain ⟨q,hq⟩ := trueChartPoincare B U O C (fun x hx=>(db x hx).differentiableWithinAt) alg
  let ζ := fun x=>q x-q x₀
  have hz (x : SpaceTimeModel) (hx : x∈U) : HasFDerivAt ζ (B x) x := (hq x hx).sub_const _
  have zs : ContDiffOn ℝ ∞ ζ U := by
    apply actual_chart_scalar_smooth_from_partial ζ U O (fun x hx=>(hz x hx).differentiableAt)
    intro i
    apply ((vs i).sub (ws i)).congr
    intro x hx
    change fderiv ℝ ζ x (eAxis i)=_
    rw [(hz x hx).fderiv,c30rGaugeOne_axis]
    rfl
  have zt := actual_zero_time_derivative_translation U C ζ (fun x hx=>(hz x hx).differentiableAt) (by
    intro x hx
    rw [(hz x hx).fderiv,c30rGaugeOne_axis]
    exact sub_eq_zero.mpr (clock x hx))
  exact ⟨ζ,sub_self _,zs,zt,hz⟩

def c30rTimeShift (ζ : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : SpaceTimeModel :=
  x+ζ x • eAxis 0

theorem c30rTimeShift_jacobian (ζ : SpaceTimeModel→ℝ) (v : V4) (x : SpaceTimeModel)
    (d : HasFDerivAt ζ (c30rGaugeOne v) x) :
    actualChartJacobian (c30rTimeShift ζ) x=1+rankTerm stationTime v := by
  let A := (c30rGaugeOne v).smulRight (eAxis 0)
  have J : HasFDerivAt (c30rTimeShift ζ) (ContinuousLinearMap.id ℝ SpaceTimeModel+A) x :=
    (hasFDerivAt_id x).add (d.smul_const (eAxis 0))
  ext i j
  rw [actual_axis_jacobian _ x J.differentiableAt i j,J.fderiv]
  change (eAxis j+(c30rGaugeOne v (eAxis j)) • eAxis 0) i=_
  rw [c30rGaugeOne_axis]
  simp only [Matrix.add_apply,rankTerm_slot,Matrix.one_apply,stationTime]
  change (if i=j then 1 else 0)+v j*(if i=0 then 1 else 0)=_
  by_cases hi : i=0 <;> simp [hi,eq_comm,mul_comm]

theorem c30rTwoPull_product (A B : R4) (Z : Two) :
    pullActualTwo (fun a i=>((A*B) a i:ℂ)) Z=
     pullActualTwo (fun a i=>(B a i:ℂ)) (pullActualTwo (fun a i=>(A a i:ℂ)) Z) := by
  have r : complexReMatrix (pullActualTwo (fun a i=>((A*B) a i:ℂ)) Z)=
      complexReMatrix (pullActualTwo (fun a i=>(B a i:ℂ)) (pullActualTwo (fun a i=>(A a i:ℂ)) Z)) := by
    simp only [actual_complexReMatrix_pull,Matrix.transpose_mul,Matrix.mul_assoc]
  have m : complexImMatrix (pullActualTwo (fun a i=>((A*B) a i:ℂ)) Z)=
      complexImMatrix (pullActualTwo (fun a i=>(B a i:ℂ)) (pullActualTwo (fun a i=>(A a i:ℂ)) Z)) := by
    simp only [actual_complexImMatrix_pull,Matrix.transpose_mul,Matrix.mul_assoc]
  funext i j
  exact Complex.ext (congrArg (fun M : R4=>M i j) r) (congrArg (fun M : R4=>M i j) m)

theorem c30rTwoField_shift (T w v : V4) (D : ℝ) (k : ℂ) (Z : Two)
    (nz : D≠0) (norm : (∑ i,T i*w i)=1-D) :
    scaleForm k (pullActualTwo (fun a i=>(actualRankA T v D a i:ℂ)) Z) =
      pullActualTwo (fun a i=>((1+rankTerm T (v-w)) a i:ℂ))
       (scaleForm k (pullActualTwo (fun a i=>(actualRankA T w D a i:ℂ)) Z)) := by
  have decomp := actual_rank_compose_basic T w (v-w) D nz norm
  rw [show w+(v-w)=v by abel] at decomp
  rw [decomp,c30rTwoPull_product,actual_pullConstant_scale]

/-- The two gauges give the same metric and both whole complex Maxwell
forms after an actual basic time translation. The inverse is the
opposite translation, not a choice of a new primitive. -/
theorem c30rTrueGaugeOverlap
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H)
    (φS : translationInvariantOn (eAxis 0) Φ Ω)
    (FS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>F y i j) Ω)
    (s : ℝ) (s0 : 0≤s) (s1 : s≤1) (w v : SpaceTimeModel→V4)
    (ws : ∀ i,ContDiffOn ℝ ∞ (fun x=>w x i) Ω) (vs : ∀ i,ContDiffOn ℝ ∞ (fun x=>v x i) Ω)
    (wn : ∀ x∈Ω,w x 0=1-(registeredAngleDenPoly (originalU E)).eval x s)
    (vn : ∀ x∈Ω,v x 0=1-(registeredAngleDenPoly (originalU E)).eval x s)
    (wc : ∀ x∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w z)) x)=registeredPrimitiveTheta (originalU E) H s x)
    (vc : ∀ x∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (v z)) x)=registeredPrimitiveTheta (originalU E) H s x)
    (o : SpaceTimeModel) (ho : o∈Ω) :
    let t := Real.arccos s
    let U := originalU E
    let gm := fun (b : SpaceTimeModel→V4)=>registeredAngleMetric g U (fun _=>b) t
    let p₁ := fun (b : SpaceTimeModel→V4)=>registeredAngleFirst U Φ F H (fun _=>b) t
    let p₂ := fun (b : SpaceTimeModel→V4)=>registeredAngleSecond U H (fun _=>b) t
    ∃ ζ : SpaceTimeModel→ℝ, ζ o=0 ∧ ContDiffOn ℝ ∞ ζ Ω ∧
      translationInvariantOn (eAxis 0) ζ Ω ∧ ∀ x∈Ω,
      HasFDerivAt ζ (c30rGaugeOne (v x-w x)) x ∧
      (∀ᶠ y in 𝓝 o,c30rTimeShift ζ y∈Ω) ∧
      ∀ h : c30rTimeShift ζ x∈Ω,registeredChiParameter U x s≠0 →
      let B := actualChartJacobian (c30rTimeShift ζ) x
      c30rTimeShift (fun y=> -ζ y) (c30rTimeShift ζ x)=x ∧ IsUnit B.det ∧
      gm v x=actualCoordinatePull (c30rTimeShift ζ) (gm w) x ∧
      p₁ v x=pullActualTwo (fun a i=>(B a i:ℂ)) (p₁ w (c30rTimeShift ζ x)) ∧
      p₂ v x=pullActualTwo (fun a i=>(B a i:ℂ)) (p₂ w (c30rTimeShift ζ x)) := by
  intro t U gm p₁ p₂
  obtain ⟨ζ,z₀,zs,zt,zd⟩ := c30rOverlapPotential Ω P.ernst.isOpen P.ernst.convex o ho w v ws vs
    (fun x hx=>(vn x hx).trans (wn x hx).symm) (fun x hx=>(vc x hx).trans (wc x hx).symm)
  have φo : c30rTimeShift ζ o=o := by simp [c30rTimeShift,z₀]
  have cont : ContinuousAt (c30rTimeShift ζ) o :=
    continuousAt_id.add ((zd o ho).continuousAt.smul continuousAt_const)
  obtain ⟨angle,_,gStat,fStat,hStat,_⟩ := actual_classification_c30r_local_action Ω g E Φ F H P φS FS s s0 s1 w ws wn wc
  refine ⟨ζ,z₀,zs,zt,?_⟩
  intro x hx
  have ev : ∀ᶠ y in 𝓝 o,c30rTimeShift ζ y∈Ω :=
    cont (by rw [φo]; exact P.ernst.isOpen.mem_nhds ho)
  refine ⟨zd x hx,ev,?_⟩
  intro ret reg B
  have sameTime : ζ (c30rTimeShift ζ x)=ζ x := zt _ x hx ret
  have inv : c30rTimeShift (fun y=> -ζ y) (c30rTimeShift ζ x)=x := by
    change (x+ζ x • eAxis 0)+(-ζ (c30rTimeShift ζ x)) • eAxis 0=x
    rw [sameTime,neg_smul]
    abel
  have b : B=1+rankTerm stationTime (v x-w x) := c30rTimeShift_jacobian ζ _ x (zd x hx)
  have zero : (∑ i,stationTime i*(v x-w x) i)=0 := by
    simp [stationTime,ite_mul,Pi.sub_apply,vn x hx,wn x hx]
  have det : IsUnit B.det := by rw [b,actual_basicGauge_determinant_one _ _ zero]; exact isUnit_one
  have cs : Real.cos t=s := angle
  have hd : registeredAngleD U t x=(registeredAngleDenPoly U).eval x s := by
    rw [actual_registered_den_poly_eval]
    change Complex.normSq (denominator (U x) ((Real.cos t:ℝ):ℂ))=_
    rw [cs]; rfl
  have nz : registeredAngleD U t x≠0 := by
    rw [hd,actual_registered_den_poly_eval]
    exact (Complex.normSq_pos.mpr reg).ne'
  have norm : (∑ i,stationTime i*w x i)=1-registeredAngleD U t x := by
    simp [stationTime,ite_mul,hd,wn x hx,U]
  have G : gm w (c30rTimeShift ζ x)=gm w x := by ext i j; exact gStat i j _ x hx ret
  have I : p₁ w (c30rTimeShift ζ x)=p₁ w x := by funext i j; exact fStat i j _ x hx ret
  have J : p₂ w (c30rTimeShift ζ x)=p₂ w x := by funext i j; exact hStat i j _ x hx ret
  refine ⟨inv,det,?_,?_,?_⟩
  · change actualRankMetric (g x) stationTime (v x) (registeredAngleD U t x)=B.transpose*gm w (c30rTimeShift ζ x)*B
    rw [G,b]
    have m := actual_added_primitive_metric_is_gauge (g x) stationTime (w x) (v x-w x) _ nz norm
    rw [show w x+(v x-w x)=v x by abel] at m
    exact m
  · rw [I,b]; exact c30rTwoField_shift stationTime (w x) (v x) _ _ _ nz norm
  · rw [J,b]; exact c30rTwoField_shift stationTime (w x) (v x) _ _ _ nz norm

#print axioms c30rOverlapPotential
#print axioms c30rTrueGaugeOverlap
end
end EMClassification.Tod3.ChartCovariance
