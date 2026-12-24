import C30RTod5TheActualDegenerateStationaryGraphFluxReadsItsPhysicalRadialAndBothAngularRowsInTheNativeMatrixR2
import C30RTod5TheSameDegenerateModelGraphHasItsActualRadialCurrentAndBothInheritedAngularContributionsHaveZeroDivergenceR3

namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ang" => ℝ×ℝ
def c30rTod5DegenerateNativeAngle (z : SpaceTimeModel) : Ang := (z 2,z 3)
def c30rTod5DegenerateAngleSlots (v : Ang) : Fin 2→ℝ := ![v.1,v.2]

/-- The same genuine degenerate model, with its original stationary
angles and its unchanged radial differential, has precisely the
radial current derivative divided by the actual normalized angular
factor. Both real angular slots enter the true normal flux and cancel
by their original area and Γ invariance. The radius coefficient x may
be the actual positive rounded radius while the derivative is still
with respect to the true signed radial coordinate. -/
theorem c30rTod5_the_actual_degenerate_stationary_model_has_the_exact_radial_current_divergence_through_its_real_rounded_join
    (G : Cov2) (p : GraphSlopeField) (O : Set SpaceTimeModel) (OO : IsOpen O)
    (z : SpaceTimeModel) (Z : z∈O)
    (Γ : Ang→ℝ) (γ : Ang→Matrix (Fin 2) (Fin 2) ℝ) (W Y : Ang→Ang)
    (x b : ℝ→ℝ)
    (model : ∀ y∈O,
       let a := c30rTod5DegenerateNativeAngle y
       G y=c30rTod5DegenerateStationaryPhysicalMatrix (Γ a) (x (y 1)) (γ a)
         (c30rTod5DegenerateAngleSlots (W a)) (c30rTod5DegenerateAngleSlots (Y a)))
    (slope : ∀ y∈O,∀ i,p y i=if i=0 then b (y 1) else 0)
    (price : ∀ y∈O,
      let a := c30rTod5DegenerateNativeAngle y
      0<Γ a ∧ 0<(γ a).det ∧ 0<x (y 1) ∧ 0<1-(x (y 1))^4*(b (y 1))^2)
    (gD : MetricJetAt G z) (gI : MetricJetAt (fun y=>(G y)⁻¹) z) (gS : (G z).transpose=G z)
    (pd : ∀ i,DifferentiableAt ℝ (fun y=>p y i) z)
    (a : Ang) (az : a=c30rTod5DegenerateNativeAngle z)
    (ΓD : DifferentiableAt ℝ Γ a)
    (ρD : DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) a)
    (WD : DifferentiableAt ℝ W a) (YD : DifferentiableAt ℝ Y a)
    (ΓW : fderiv ℝ Γ a (W a)=0) (ΓY : fderiv ℝ Γ a (Y a)=0)
    (divW : c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • W y) a=0)
    (divY : c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y y) a=0)
    (k : ℝ) (dq : HasDerivAt
      (fun s=>(x s)^3*b s/Real.sqrt (1-(x s)^4*(b s)^2)) k (z 1)) :
    chartVectorDivergence G (stationaryGraphNormalCoord G p) z=k/Real.sqrt (Γ a) := by
  let ang := c30rTod5DegenerateNativeAngle
  let d := fun y : Ang=>Real.sqrt (γ y).det
  let Q := fun t : ℝ=>(x t)^3*b t/Real.sqrt (1-(x t)^4*(b t)^2)
  let r := x (z 1)
  let s := b (z 1)
  let R := Real.sqrt (1-r^4*s^2)
  let A := fun y : Ang => d y * Real.sqrt (Γ y) / R
  let Fθ := fun y : Ang=>(-(A y)) • W y+(-(A y/r)) • Y y
  let F := fun i : Ix3=>fun y=>stationaryGraphSpatialFlux G p y i
  have fieldRead (y : SpaceTimeModel) (T : y∈O) :=
    c30rTod5_the_original_degenerate_stationary_metric_reads_the_actual_weighted_radial_and_angular_barrier_current
      G p y (Γ (ang y)) (x (y 1)) (b (y 1)) (γ (ang y))
      (c30rTod5DegenerateAngleSlots (W (ang y))) (c30rTod5DegenerateAngleSlots (Y (ang y)))
      (price y T).1 (price y T).2.2.1 (price y T).2.1 (model y T) (slope y T) (price y T).2.2.2
  obtain ⟨Γ₀,γ₀,r₀,P₀⟩ := price z Z
  have Γa : 0<Γ a := by rwa [az]
  have da : 0<d a := Real.sqrt_pos.2 (by rwa [az])
  have detNeg : (G z).det<0 := by
    rw [model z Z,(c30rTod5_the_same_degenerate_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns
      (Γ (ang z)) r (γ (ang z)) _ _ Γ₀ r₀ γ₀).1]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos Γ₀)) γ₀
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
      have old : G z = c30rTod5DegenerateStationaryPhysicalMatrix (Γ (ang z))
          (x (z 1)) (γ (ang z)) (c30rTod5DegenerateAngleSlots (W (ang z)))
          (c30rTod5DegenerateAngleSlots (Y (ang z))) := model z Z
      have new : G w = c30rTod5DegenerateStationaryPhysicalMatrix (Γ (ang w))
          (x (w 1)) (γ (ang w)) (c30rTod5DegenerateAngleSlots (W (ang w)))
          (c30rTod5DegenerateAngleSlots (Y (ang w))) := model w T
      change G w = G z
      rw [new,old,h₁,h₂]
    · funext i
      rw [slope _ T,slope z Z,r0]
  have reads (y : SpaceTimeModel) (T : y∈O) :
      F 0 y=d (ang y)*Real.sqrt (Γ (ang y))*Q (y 1) := by
    calc
      _=(d (ang y)*Real.sqrt (Γ (ang y))/Real.sqrt (1-(x (y 1))^4*(b (y 1))^2))*
            (x (y 1))^3*b (y 1) := (fieldRead y T).2.2.1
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
  have BD : DifferentiableAt ℝ (fun y : Ang => -(A y / r)) a := by
    have eq : (fun y : Ang => -(A y / r)) = (fun y : Ang => A y * (-r⁻¹)) := by
      funext y
      rw [div_eq_mul_inv,mul_neg]
    rw [eq]
    exact (AD.hasFDerivAt.mul_const (-r⁻¹)).differentiableAt
  have θD : DifferentiableAt ℝ Fθ a := (AD.neg.smul WD).add (BD.smul YD)
  have wD : DifferentiableAt ℝ (fun y=>d y • W y) a := ρD.smul WD
  have yD : DifferentiableAt ℝ (fun y=>d y • Y y) a := ρD.smul YD
  have Zθ : c30rTod5ActualPlaneVectorDivergence Fθ a=0 :=
    c30rTod5_the_same_degenerate_radial_barrier_has_zero_true_angular_flux_divergence_in_both_original_fields
      Γ d W Y a ΓD Γa ΓW ΓY wD yD divW divY r s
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
    fderiv ℝ (F 2) z (eAxis 3))/(Γ (ang z)*d (ang z))=_
  have h₁ := aD 0
  have h₂ := aD 1
  change fderiv ℝ (F 1) z (eAxis 2)=(fderiv ℝ Fθ a (1,0)).1 at h₁
  change fderiv ℝ (F 2) z (eAxis 3)=(fderiv ℝ Fθ a (0,1)).2 at h₂
  change (fderiv ℝ Fθ a (1,0)).1+(fderiv ℝ Fθ a (0,1)).2=0 at Zθ
  rw [rD,h₁,h₂,add_assoc,Zθ,add_zero]
  have atZ : ang z = a := az.symm
  rw [atZ]
  have S : 0<Real.sqrt (Γ a) := Real.sqrt_pos.2 Γa
  have frac : d a*Real.sqrt (Γ a)/(Γ a*d a)=1/Real.sqrt (Γ a) := by
    apply (div_eq_div_iff (mul_ne_zero Γa.ne' da.ne') S.ne').2
    rw [mul_assoc,Real.mul_self_sqrt Γa.le,one_mul,mul_comm (d a) (Γ a)]
  calc
    _=k*(d a*Real.sqrt (Γ a)/(Γ a*d a)) := by ring
    _=_ := by rw [frac]; ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_degenerate_stationary_model_has_the_exact_radial_current_divergence_through_its_real_rounded_join