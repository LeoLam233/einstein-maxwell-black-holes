import C30RTod5TheRoundedOriginalRindlerStationaryModelHasItsExactNativeRadialAndAngularBarrierFluxR3
import C30RTod5TheActualEvenRoundedDegenerateEndPowerBarrierHasBothPhysicalStrictSignsThroughTheSameSignedJoinR2

namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ang" => ℝ×ℝ

/-- The nondegenerate cap reads its real rounded radius x=κρ in the metric,
while derivatives are taken in the original signed coordinate. The actual
physical divergence is the radial current's ordinary derivative times
the genuine normal factor; the Y term cancels by angular invariance. -/
theorem c30rTod5_the_actual_rindler_stationary_model_has_the_exact_radial_current_divergence_through_its_real_rounded_join
    (G : Cov2) (p : GraphSlopeField) (O : Set SpaceTimeModel) (OO : IsOpen O)
    (z : SpaceTimeModel) (Z : z∈O)
    (Γ : Ang→ℝ) (γ : Ang→Matrix (Fin 2) (Fin 2) ℝ) (Y : Ang→Ang)
    (x b : ℝ→ℝ)
    (model : ∀ y∈O,
       let a := c30rTod5DegenerateNativeAngle y
       G y=c30rTod5RindlerStationaryPhysicalMatrix (Γ a) (x (y 1)) (γ a)
         (c30rTod5DegenerateAngleSlots (Y a)))
    (slope : ∀ y∈O,∀ i,p y i=if i=0 then b (y 1) else 0)
    (price : ∀ y∈O,
      let a := c30rTod5DegenerateNativeAngle y
      0<Γ a ∧ 0<(γ a).det ∧ 0<x (y 1) ∧ 0<1-(x (y 1))^2*(b (y 1))^2)
    (gD : MetricJetAt G z) (gI : MetricJetAt (fun y=>(G y)⁻¹) z) (gS : (G z).transpose=G z)
    (pd : ∀ i,DifferentiableAt ℝ (fun y=>p y i) z)
    (a : Ang) (az : a=c30rTod5DegenerateNativeAngle z)
    (ΓD : DifferentiableAt ℝ Γ a)
    (ρD : DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) a)
    (YD : DifferentiableAt ℝ Y a)
    (ΓY : fderiv ℝ Γ a (Y a)=0)
    (divY : c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y y) a=0)
    (k : ℝ) (dq : HasDerivAt
      (fun s=>(x s)^2*b s/Real.sqrt (1-(x s)^2*(b s)^2)) k (z 1)) :
    chartVectorDivergence G (stationaryGraphNormalCoord G p) z=k/(Real.sqrt (Γ a)*x (z 1)) := by
  let ang := c30rTod5DegenerateNativeAngle
  let d := fun y : Ang=>Real.sqrt (γ y).det
  let Q := fun t : ℝ=>(x t)^2*b t/Real.sqrt (1-(x t)^2*(b t)^2)
  let r := x (z 1)
  let s := b (z 1)
  let R := Real.sqrt (1-r^2*s^2)
  let A := fun y : Ang => d y * Real.sqrt (Γ y) / R
  let Fθ := fun y : Ang=>(-(A y)) • Y y
  let F := fun i : Ix3=>fun y=>stationaryGraphSpatialFlux G p y i
  have fieldRead (y : SpaceTimeModel) (T : y∈O) :=
    c30rTod5_the_original_rindler_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current
      G p y (Γ (ang y)) (x (y 1)) (b (y 1)) (γ (ang y))
      (c30rTod5DegenerateAngleSlots (Y (ang y)))
      (price y T).1 (price y T).2.2.1 (price y T).2.1 (model y T) (slope y T) (price y T).2.2.2
  obtain ⟨Γ₀,γ₀,r₀,P₀⟩ := price z Z
  have Γa : 0<Γ a := by rwa [az]
  have da : 0<d a := Real.sqrt_pos.2 (by rwa [az])
  have detNeg : (G z).det<0 := by
    rw [model z Z,(c30rTod5_the_same_rindler_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns
      (Γ (ang z)) r (γ (ang z)) _ Γ₀ r₀ γ₀).1]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (mul_pos Γ₀ r₀))) γ₀
  have gP : 0<stationaryGraphPressure G p z := by
    rw [(fieldRead z Z).1]
    exact div_pos P₀ (mul_pos Γ₀ (sq_pos_of_pos r₀))
  have fD (i : Ix3) : DifferentiableAt ℝ (F i) z :=
    (chartVolume_differentiable G z gD detNeg).mul
      (stationaryGraphNormalCoord_differentiable G p z gI pd gP i.succ)
  have coordinate (i j : Ix4) (t : ℝ) :
      normChartLine z (eAxis i) t j=z j+t*(if j=i then 1 else 0) := by
    simp [normChartLine,eAxis]
  have stay (i : Ix4) : ∀ᶠ t : ℝ in 𝓝 0,normChartLine z (eAxis i) t∈O := by
    have h := (normChartLine_jet z (eAxis i)).continuousAt
    change Tendsto (normChartLine z (eAxis i)) (𝓝 (0 : ℝ))
      (𝓝 (normChartLine z (eAxis i) 0)) at h
    rw [show normChartLine z (eAxis i) 0 = z by simp [normChartLine]] at h
    exact h.eventually (OO.mem_nhds Z)
  have r0 (t : ℝ) : normChartLine z (eAxis 0) t 1=z 1 := by simp [coordinate]
  have a0 (t : ℝ) : ang (normChartLine z (eAxis 0) t)=ang z := by
    apply Prod.ext <;> simp [ang,c30rTod5DegenerateNativeAngle,coordinate]
  have tg : ∀ᶠ t : ℝ in 𝓝 0,G (normChartLine z (eAxis 0) t)=G z ∧
      p (normChartLine z (eAxis 0) t)=p z := by
    filter_upwards [stay 0] with t T
    constructor
    · let w := normChartLine z (eAxis 0) t
      have h₁ : w 1 = z 1 := r0 t
      have h₂ : ang w = ang z := a0 t
      have old : G z = c30rTod5RindlerStationaryPhysicalMatrix (Γ (ang z))
          (x (z 1)) (γ (ang z))
          (c30rTod5DegenerateAngleSlots (Y (ang z))) := model z Z
      have new : G w = c30rTod5RindlerStationaryPhysicalMatrix (Γ (ang w))
          (x (w 1)) (γ (ang w))
          (c30rTod5DegenerateAngleSlots (Y (ang w))) := model w T
      change G w = G z
      rw [new,old,h₁,h₂]
    · funext i
      rw [slope _ T,slope z Z,r0]
  have reads (y : SpaceTimeModel) (T : y∈O) :
      F 0 y=d (ang y)*Real.sqrt (Γ (ang y))*Q (y 1) := by
    calc
      _=(d (ang y)*Real.sqrt (Γ (ang y))/Real.sqrt (1-(x (y 1))^2*(b (y 1))^2))*
            (x (y 1))^2*b (y 1) := (fieldRead y T).2.2.1
      _=_ := by dsimp only [Q]; ring
  have qD : HasDerivAt (fun t : ℝ=>Q (z 1+t)) k 0 := by
    have n : HasDerivAt (fun t : ℝ=>z 1+t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add (z 1)
    have qz : HasDerivAt Q k ((fun t : ℝ=>z 1+t) 0) := by simpa only [add_zero] using dq
    simpa only [Function.comp_def,mul_one] using qz.comp 0 n
  have rD : fderiv ℝ (F 0) z (eAxis 1)=d a*Real.sqrt (Γ a)*k := by
    have rE : (fun t : ℝ=>d a*Real.sqrt (Γ a)*Q (z 1+t))=ᶠ[𝓝 0]
        (F 0∘normChartLine z (eAxis 1)) := by
      filter_upwards [stay 1] with t T
      have A1 : ang (normChartLine z (eAxis 1) t)=a := by
        rw [az]
        apply Prod.ext <;> simp [ang,c30rTod5DegenerateNativeAngle,coordinate]
      have r1 : normChartLine z (eAxis 1) t 1=z 1+t := by simp [coordinate]
      simp only [Function.comp_apply,reads _ T,A1,r1]
    exact (norm_chart_line_differentiates _ (eAxis 1) (fD 0)).unique
      ((qD.const_mul (d a*Real.sqrt (Γ a))).congr_of_eventuallyEq rE.symm)
  have dD : DifferentiableAt ℝ d a := ρD
  have gammaD : DifferentiableAt ℝ (fun y : Ang => Real.sqrt (Γ y)) a :=
    ΓD.sqrt Γa.ne'
  have Dprod : DifferentiableAt ℝ (fun y : Ang => d y * Real.sqrt (Γ y)) a :=
    dD.mul gammaD
  have AD : DifferentiableAt ℝ A a := by
    simpa only [A,div_eq_mul_inv] using (Dprod.hasFDerivAt.mul_const R⁻¹).differentiableAt
  have θD : DifferentiableAt ℝ Fθ a := AD.neg.smul YD
  have yD : DifferentiableAt ℝ (fun y=>d y • Y y) a := ρD.smul YD
  have zD : DifferentiableAt ℝ (fun y : Ang=>d y • (0:Ang)) a := ρD.smul (differentiableAt_const _)
  have zV : c30rTod5ActualPlaneVectorDivergence (fun y : Ang=>d y • (0:Ang)) a=0 := by
    simp [c30rTod5ActualPlaneVectorDivergence]
  have Dθ :=
    c30rTod5_the_same_degenerate_radial_barrier_has_zero_true_angular_flux_divergence_in_both_original_fields
      Γ d (fun _=>0) Y a ΓD Γa (map_zero _) ΓY zD yD zV divY 1 (r*s)
  have square:1-(1:ℝ)^4*(r*s)^2=1-r^2*s^2:=by ring
  have Zθ : c30rTod5ActualPlaneVectorDivergence Fθ a=0 := by
    simpa only [square,smul_zero,zero_add,div_one,Fθ,A,R] using Dθ
  have aD (i : Fin 2) :
      let v : Ang := if i=0 then (1,0) else (0,1)
      fderiv ℝ (F i.succ) z (eAxis i.succ.succ)=
        c30rTod5DegenerateAngleSlots (fderiv ℝ Fθ a v) i := by
    intro v
    let v' : Ang→L[ℝ]ℝ :=
      if i=0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
    have vA (y : Ang) : v' y=c30rTod5DegenerateAngleSlots y i := by fin_cases i <;> rfl
    have T (t : ℝ) : ang (normChartLine z (eAxis i.succ.succ) t)=a+t • v := by
      rw [az]
      fin_cases i <;> apply Prod.ext <;> simp [ang,c30rTod5DegenerateNativeAngle,v,coordinate]
    have rr (t : ℝ) : normChartLine z (eAxis i.succ.succ) t 1=z 1 := by
      fin_cases i <;> simp [coordinate]
    have ne : (v'∘Fθ)∘(fun t : ℝ=>a+t • v)=ᶠ[𝓝 (0:ℝ)]
        F i.succ ∘ normChartLine z (eAxis i.succ.succ) := by
      filter_upwards [stay i.succ.succ] with t ht
      have m := (fieldRead _ ht).2.2.2 i
      rw [rr,T] at m
      rw [Function.comp_apply]
      change v' (Fθ (a+t • v))=F i.succ (normChartLine z (eAxis i.succ.succ) t)
      rw [vA]
      change c30rTod5DegenerateAngleSlots (Fθ (a+t • v)) i =
        stationaryGraphSpatialFlux G p (normChartLine z (eAxis i.succ.succ) t) i.succ
      rw [m]
      fin_cases i <;> simp [Fθ,A,d,R,r,s,c30rTod5DegenerateAngleSlots,Prod.smul_mk] <;> ring
    have hF := v'.hasFDerivAt.comp a θD.hasFDerivAt
    have k : HasDerivAt (fun t : ℝ=>a+t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a
    have comp := hF.comp_hasDerivAt_of_eq 0 k (by simp)
    have E := (norm_chart_line_differentiates _ (eAxis i.succ.succ) (fD i.succ)).unique
      (comp.congr_of_eventuallyEq ne.symm)
    exact E.trans (vA _)
  rw [stationaryGraphMeanCurvature_reads_actual_spatialDiv G p z gD gS detNeg gI pd gP tg,
    Fin.sum_univ_three,(fieldRead z Z).2.1]
  change (fderiv ℝ (F 0) z (eAxis 1)+fderiv ℝ (F 1) z (eAxis 2)+
    fderiv ℝ (F 2) z (eAxis 3))/(Γ (ang z)*r*d (ang z))=_
  have h₁ := aD 0
  have h₂ := aD 1
  change fderiv ℝ (F 1) z (eAxis 2)=(fderiv ℝ Fθ a (1,0)).1 at h₁
  change fderiv ℝ (F 2) z (eAxis 3)=(fderiv ℝ Fθ a (0,1)).2 at h₂
  change (fderiv ℝ Fθ a (1,0)).1+(fderiv ℝ Fθ a (0,1)).2=0 at Zθ
  rw [rD,h₁,h₂,add_assoc,Zθ,add_zero]
  have atZ : ang z = a := az.symm
  rw [atZ]
  have S : 0<Real.sqrt (Γ a) := Real.sqrt_pos.2 Γa
  have frac : d a*Real.sqrt (Γ a)/(Γ a*r*d a)=1/(Real.sqrt (Γ a)*r) := by
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero Γa.ne' r₀.ne') da.ne') (mul_ne_zero S.ne' r₀.ne')).2
    calc
      _=(Real.sqrt (Γ a))^2*r*d a:=by ring
      _=_:=by rw [Real.sq_sqrt Γa.le]; simp [r]
  calc
    _=k*(d a*Real.sqrt (Γ a)/(Γ a*r*d a)) := by ring
    _=_ := by rw [frac]; change k*(1/(Real.sqrt (Γ a)*r))=k/(Real.sqrt (Γ a)*r); ring


/-- On the original signed rounded cap, the smooth extension of the
real power height is a genuine strict upper barrier for the same
physical metric, including the seam. Its negative is a true lower
barrier, with the very same pressure. The radial derivative is the
signed differential, not the derivative of the regularized radius. -/
theorem c30rTod5_the_original_rounded_nondegenerate_power_height_and_its_negative_are_spacelike_and_have_opposite_strict_physical_curvatures_through_the_join
    (R u v ref cap : ℝ) (u₀ : 0<u) (uv : u<v) (vR : v<R)
    (refO : ref∈Ioo v R) (capO : cap∈Ioo v R)
    (x Q β : ℝ → ℝ)
    (xC : ContDiffOn ℝ ∞ x (Ioo (-R) R)) (QC : ContDiffOn ℝ ∞ Q (Ioo (-R) R))
    (xp : ∀ s∈Ioo (-R) R, 0<x s) (xe : ∀ s∈Ioo (-R) R, x (-s)=x s)
    (qneg : ∀ s∈Ico (0:ℝ) R,Q s<0) (qdec : ∀ s∈Ico (0:ℝ) R,deriv Q s<0)
    (orig : ∀ s∈Ioo v R, DifferentiableAt ℝ β s ∧
      0<1-(x s)^2*(deriv β s)^2 ∧
      Q s=(x s)^2*deriv β s/Real.sqrt (1-(x s)^2*(deriv β s)^2))
    (a L : ℝ) (a₀ : 0<a)
    (budget : ∀ s∈Icc (0:ℝ) cap,a≤(x s)^2 ∧ |Q s|≤L)
    (G : Cov2) (O : Set SpaceTimeModel) (OO : IsOpen O)
    (radial : ∀ z∈O,z 1∈Ioo (-R) R)
    (Γ : Ang → ℝ) (γ : Ang → Matrix (Fin 2) (Fin 2) ℝ) (Y : Ang → Ang)
    (model : ∀ z∈O,
      let θ := c30rTod5DegenerateNativeAngle z
      G z = c30rTod5RindlerStationaryPhysicalMatrix (Γ θ) (x (z 1)) (γ θ)
        (c30rTod5DegenerateAngleSlots (Y θ)))
    (jet : ∀ z∈O,MetricJetAt G z ∧ MetricJetAt (fun y => (G y)⁻¹) z ∧ (G z).transpose=G z)
    (nativeAngles : ∀ z∈O, let θ := c30rTod5DegenerateNativeAngle z
      0<Γ θ ∧ 0<(γ θ).det ∧ DifferentiableAt ℝ Γ θ ∧
      DifferentiableAt ℝ (fun y => Real.sqrt (γ y).det) θ ∧
      DifferentiableAt ℝ Y θ ∧ fderiv ℝ Γ θ (Y θ) = 0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y => Real.sqrt (γ y).det • Y y) θ = 0) :
    ∃ (q h : ℝ → ℝ),
      ContDiffOn ℝ ∞ h (Ioo (-R) R) ∧
      (∀ s∈Ioo (-R) R,h (-s)=h s) ∧ EqOn h β (Ioo v R) ∧
      (∀ s∈Icc (0:ℝ) cap,|h s-β cap|≤(L/a)*(cap-s)) ∧
      (∀ s∈Ioo (-R) R,
        0<1-(x s)^2*(deriv h s)^2 ∧
        (x s)^2*deriv h s/Real.sqrt (1-(x s)^2*(deriv h s)^2)=q s ∧ deriv q s<0) ∧
      ∀ z∈O,
        let P := fun (ε : ℝ) (y : SpaceTimeModel) (j : Ix3) =>
          if j=0 then ε*deriv h (y 1) else 0
        0<stationaryGraphPressure G (P 1) z ∧
        0<stationaryGraphPressure G (P (-1)) z ∧
        chartVectorDivergence G (stationaryGraphNormalCoord G (P 1)) z<0 ∧
        0<chartVectorDivergence G (stationaryGraphNormalCoord G (P (-1))) z := by
  let μ := fun s : ℝ => (x s)^2
  let ν := fun s : ℝ => (x s)^2
  have μC : ContDiffOn ℝ ∞ μ (Ioo (-R) R) := xC.pow 2
  have νC : ContDiffOn ℝ ∞ ν (Ioo (-R) R) := xC.pow 2
  have μ₀ (s : ℝ) (S : s∈Ioo (-R) R) : 0<μ s := pow_pos (xp s S) 2
  have ν₀ (s : ℝ) (S : s∈Ioo (-R) R) : 0≤ν s := pow_nonneg (xp s S).le 2
  have μE (s : ℝ) (S : s∈Ioo (-R) R) : μ (-s)=μ s := by simp only [μ,xe s S]
  have νE (s : ℝ) (S : s∈Ioo (-R) R) : ν (-s)=ν s := by simp only [ν,xe s S]
  obtain ⟨q,h,hC,hEven,rad,outer,capHeight⟩ :=
    c30rTod5_the_actual_end_power_barrier_extends_across_its_signed_join_without_changing_its_real_outer_height
      R u v ref cap u₀ uv vR refO capO μ ν Q β μC νC QC μ₀ ν₀ μE νE qneg qdec orig a L a₀ budget
  refine ⟨q,h,hC,hEven,outer,capHeight,rad,?_⟩
  intro z Z P
  let θ := c30rTod5DegenerateNativeAngle z
  let r : ℝ := z 1
  let X : SpaceTimeModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix4 => ℝ) 1
  have zr : r∈Ioo (-R) R := radial z Z
  obtain ⟨Γp,γp,ΓD,areaD,YD,ΓY,divY⟩ := nativeAngles z Z
  have J : ContDiffAt ℝ ∞ h r := (hC r zr).contDiffAt (isOpen_Ioo.mem_nhds zr)
  have H₁ : ContDiffAt ℝ 1 (fderiv ℝ h) r := J.fderiv_right (by simp [minSmoothness])
  have H₂ : DifferentiableAt ℝ (deriv h) r := by
    let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
    change DifferentiableAt ℝ (ev ∘ fderiv ℝ h) r
    exact ev.differentiableAt.comp r (H₁.differentiableAt (by norm_num))
  have qSlope : deriv q r<0 := (rad r zr).2.2
  have qD : DifferentiableAt ℝ q r := differentiableAt_of_deriv_ne_zero qSlope.ne
  have each (ε : ℝ) (εsq : ε^2=1) :
      0<stationaryGraphPressure G (P ε) z ∧
      chartVectorDivergence G (stationaryGraphNormalCoord G (P ε)) z =
        ε*deriv q r/(Real.sqrt (Γ θ)*x r) := by
    let b := fun s : ℝ => ε*deriv h s
    have bD : DifferentiableAt ℝ b r := (H₂.hasFDerivAt.const_mul ε).differentiableAt
    have pd (i : Ix3) : DifferentiableAt ℝ (fun y => P ε y i) z := by
      by_cases U : i=0
      · have E : (fun y : SpaceTimeModel => P ε y i) = b ∘ (X : SpaceTimeModel → ℝ) := by
          funext y
          change (if i=0 then b (X y) else 0) = b (X y)
          rw [if_pos U]
        rw [E]
        exact bD.comp z X.differentiableAt
      · simp only [P,U,ite_false]
        exact differentiableAt_const _
    have sq (s : ℝ) : (b s)^2=(deriv h s)^2 := by
      dsimp only [b]
      rw [mul_pow,εsq,one_mul]
    have pressure (y : SpaceTimeModel) (Y₀ : y∈O) :
        let a := c30rTod5DegenerateNativeAngle y
        0<Γ a ∧ 0<(γ a).det ∧ 0<x (y 1) ∧ 0<1-(x (y 1))^2*(b (y 1))^2 := by
      refine ⟨(nativeAngles y Y₀).1,(nativeAngles y Y₀).2.1,xp (y 1) (radial y Y₀),?_⟩
      rw [sq]
      exact (rad (y 1) (radial y Y₀)).1
    have slope (y : SpaceTimeModel) (_ : y∈O) :
        ∀ j,P ε y j=if j=0 then b (y 1) else 0 := fun _ => rfl
    have dq : HasDerivAt (fun s : ℝ => (x s)^2*b s/Real.sqrt (1-(x s)^2*(b s)^2))
        (ε*deriv q r) r := by
      apply (qD.hasDerivAt.const_mul ε).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds zr] with s S
      rw [sq]
      have Jq : (x s)^2*deriv h s/Real.sqrt (1-(x s)^2*(deriv h s)^2)=q s :=
        (rad s S).2.1
      calc
        _=ε*((x s)^2*deriv h s/Real.sqrt (1-(x s)^2*(deriv h s)^2)) := by
          dsimp only [b]
          ring
        _=_ := by rw [Jq]
    obtain ⟨gD,gI,gS⟩ := jet z Z
    have Pread := (c30rTod5_the_original_rindler_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current
      G (P ε) z (Γ θ) (x r) (b r) (γ θ)
      (c30rTod5DegenerateAngleSlots (Y θ)) Γp (xp r zr) γp (model z Z)
      (slope z Z) (pressure z Z).2.2.2).1
    refine ⟨?_,?_⟩
    · rw [Pread]
      exact div_pos (pressure z Z).2.2.2 (mul_pos Γp (sq_pos_of_pos (xp r zr)))
    · exact c30rTod5_the_actual_rindler_stationary_model_has_the_exact_radial_current_divergence_through_its_real_rounded_join
        G (P ε) O OO z Z Γ γ Y x b model slope pressure gD gI gS pd θ rfl
        ΓD areaD YD ΓY divY (ε*deriv q r) dq
  obtain ⟨p₁,h₁⟩ := each 1 (by norm_num)
  obtain ⟨p₂,h₂⟩ := each (-1) (by norm_num)
  refine ⟨p₁,p₂,?_,?_⟩
  · rw [h₁,one_mul]
    exact div_neg_of_neg_of_pos qSlope (mul_pos (Real.sqrt_pos.2 Γp) (xp r zr))
  · rw [h₂,neg_one_mul]
    exact div_pos (neg_pos.mpr qSlope) (mul_pos (Real.sqrt_pos.2 Γp) (xp r zr))


end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_rindler_stationary_model_has_the_exact_radial_current_divergence_through_its_real_rounded_join
#print axioms EMClassification.Tod4.c30rTod5_the_original_rounded_nondegenerate_power_height_and_its_negative_are_spacelike_and_have_opposite_strict_physical_curvatures_through_the_join
