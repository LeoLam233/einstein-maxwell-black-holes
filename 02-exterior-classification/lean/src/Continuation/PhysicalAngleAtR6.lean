import C30RLead14NativeShapeR4
import C30RLead14WeightedLogR5
import C30RLead14AngleRaw

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The single raw price used for both physical clock and physical log
angle in a real normal chart. It depends only on ambient derivative
bounds, not on the graph's second fundamental form. -/
def c30rLead14AmbientAnglePrice (I D A A₁ C₀ C₁ C₂ S : ℝ) : ℝ :=
  let L := Real.sqrt (3*(I+2*C₀^2))
  let R := 8*A₁+32*A^2
  let B₁ := 4*L*C₁+16*A*L*C₀
  let B₂ := (16*C₂+64*A₁*C₀+192*A*C₁+512*A^2*C₀)*L^2
  let C := 1+48*R*L^2+48*D*L*B₁+48*D*L*B₂
  48*S*L^2+(2*C+180*C^2)+2*(21*(2*C)^2)

theorem c30rLead14_clock_direction_second_reading
    (f : SpaceModel→ℝ) (x a : SpaceModel) (J : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fun y=>fderiv ℝ f y a) x a=fderiv ℝ (fderiv ℝ f) x a a := by
  have D := ((J.fderiv_right (m:=1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  have R := (D.clm_apply (hasFDerivAt_const (𝕜:=ℝ) a x)).fderiv
  rw [R]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,_root_.zero_apply,map_zero,zero_add]
  rfl

set_option maxHeartbeats 0 in
/-- The actual normal coordinates of a true maximal graph give all
three weighted-test prices, on the same physical clock, density and
unit observer. The shape, raised normal derivative, and trace are
computed from this very immersion, not handed in as prices. -/
theorem c30rLead14_actual_normal_maximal_graph_pays_every_weighted_jet
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (j n : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (U : Set SpaceModel) (Uo : IsOpen U) (X : x∈U)
    (H0 : actualGraphImmersionNativeH G j x=1)
    (HD : ∀ a,graphMetricD (actualGraphImmersionNativeH G j) x a=0)
    (HS : ∀ i l,ContDiffOn ℝ ∞ (fun y=>actualGraphImmersionNativeH G j y i l) U)
    (HI : ∀ y∈U,IsUnit (actualGraphImmersionNativeH G j y).det)
    (jC : ContDiffOn ℝ ∞ j U) (nC : ContDiffOn ℝ ∞ n U)
    (sigmaC : ContDiffAt ℝ 2 σ (j x))
    (near : ∀ᶠ y in 𝓝 (j x),MetricConnectionAt G y)
    (MN : ∀ y∈U,MetricJetAt G (j y) ∧ MetricConnectionAt G (j y) ∧
      (∀ v,(∀ w,chartB G (j y) w v=0)→v=0) ∧
      (∀ a,chartB G (j y) (n y) (fderiv ℝ j y a)=0)∧
      chartB G (j y) (n y) (n y)= -1 ∧ actualGraphImmersionMaximalGauge G j n y=0)
    (sigmaN : ∀ᶠ y in 𝓝 (j x),DifferentiableAt ℝ σ y)
    (F : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Fread : ∀ a b,chartB G (j x) a b=graphMinkowskiPair (F a) (F b))
    (D : IsUnit (G (j x)).det) (S : (G (j x)).transpose=G (j x))
    (q : 0<graphActualClockSquare G σ (j x))
    (future : 0< -chartB G (j x) (n x) (graphActualTemporalObserver G σ (j x)))
    (V₂ : ContDiffAt ℝ 2 (graphActualTemporalObserver G σ) (j x))
    (Vn : ∀ᶠ y in 𝓝 (j x),DifferentiableAt ℝ (graphActualTemporalObserver G σ) y)
    (I₀ Dh A A₁ C₀ C₁ C₂ Bs : ℝ)
    (I₀p : 0≤I₀) (Dhp : 0≤Dh) (Ap : 0≤A) (A₁p : 0≤A₁)
    (C₀p : 0≤C₀) (C₁p : 0≤C₁) (C₂p : 0≤C₂) (Bsp : 0≤Bs)
    (iBound : ∀ i,|(G (j x))⁻¹ i i|≤I₀)
    (gBound : ∀ i l,|G (j x) i l|≤Dh)
    (Γ : ∀ a i l,|christoffel G (j x) a i l|≤A)
    (Γ₁ : ∀ a i l k,|chartPartial (fun y=>christoffel G y a i l) (j x) k|≤A₁)
    (hS : ∀ a b,|c30rLead14ActualClockHessian G σ (j x) (eAxis a) (eAxis b)|≤Bs)
    (V0 : actualGraphWrittenCoordinateBound C₀ (graphActualTemporalObserver G σ (j x)))
    (V1 : ∀ i,actualGraphWrittenCoordinateBound C₁ (fderiv ℝ (graphActualTemporalObserver G σ) (j x) (eAxis i)))
    (V2 : ∀ i l,actualGraphWrittenCoordinateBound C₂
      (fderiv ℝ (fderiv ℝ (graphActualTemporalObserver G σ)) (j x) (eAxis i) (eAxis l))) :
    let V := graphActualTemporalObserver G σ
    let f := actualWrittenGraphAngle G j n (V∘j)
    let v := f x
    let α := (graphActualClockSquare G σ (j x))^((1/2):ℝ)
    let C := c30rLead14AmbientAnglePrice I₀ Dh A A₁ C₀ C₁ C₂ Bs
    let η := fun y=>Real.log (f y)
    let z (i : Ix3) := endUnitAxis i
    1≤v ∧ (∑ i : Ix3,(fderiv ℝ (σ∘j) x (z i))^2)=α^2*(v^2-1) ∧
      -(C*v^2)≤(∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ (σ∘j) y (z i)) x (z i)) ∧
      (1/4)*(∑ i : Ix3,(fderiv ℝ η x (z i))^2)-C*v^2≤
        ∑ i : Ix3,fderiv ℝ (fun y=>fderiv ℝ η y (z i)) x (z i) := by
  intro V f v α C η z
  let H := actualGraphImmersionNativeH G j
  let K := actualGraphImmersionNativeK G j n
  let Kf := fun y (a b : SpaceModel) => actualGraphImmersionNativeKField G j n y a b
  let Lf := normCutIntrinsicGamma H
  let k := c30rLead14TrueRaisedShape H K
  let e : Ix4→SpaceTimeModel := Fin.cases (n x) (fun i : Ix3=>fderiv ℝ j x (z i))
  let M := (MN x X).2.1
  have J (y : SpaceModel) (Y : y∈U) : ContDiffAt ℝ ∞ j y := jC.contDiffAt (Uo.mem_nhds Y)
  have N (y : SpaceModel) (Y : y∈U) : ContDiffAt ℝ ∞ n y := nC.contDiffAt (Uo.mem_nhds Y)
  have J₂ (y : SpaceModel) (Y : y∈U) : ContDiffAt ℝ (1+1) j y := (J y Y).of_le (by simp)
  have J₃ : ContDiffAt ℝ (2+1) j x := (J x X).of_le (by simp)
  have N₂ : ContDiffAt ℝ (1+1) n x := (N x X).of_le (by simp)
  have nearU : ∀ᶠ y in 𝓝 x,y∈U := Uo.mem_nhds X
  have n₀ : ∀ᶠ y in 𝓝 x,chartB G (j y) (n y) (n y)= -1 := nearU.mono (fun y Y=>(MN y Y).2.2.2.2.1)
  have n₁ : ∀ᶠ y in 𝓝 x,∀ a,chartB G (j y) (n y) (fderiv ℝ j y a)=0 :=
    nearU.mono (fun y Y=>(MN y Y).2.2.2.1)
  have SPLIT (y : SpaceModel) (Y : y∈U) (a b : SpaceModel) :
      immersionSecond G j y a b=fderiv ℝ j y (Lf y a b)+Kf y a b • n y := by
    have yy : ∀ᶠ t in 𝓝 y,t∈U := Uo.mem_nhds Y
    have ny : (∀ᶠ t in 𝓝 y,chartB G (j t) (n t) (n t)= -1) :=
      yy.mono (fun y Y=>(MN y Y).2.2.2.2.1)
    have oy : ∀ᶠ t in 𝓝 y,∀ a,chartB G (j t) (n t) (fderiv ℝ j t a)=0 :=
      yy.mono (fun y Y=>(MN y Y).2.2.2.1)
    exact (actualGraph_immersion_actual_split_and_Weingarten G j n y a b (MN y Y).1
      (MN y Y).2.1 (J₂ y Y) ((N y Y).differentiableAt (by simp)) ny oy (MN y Y).2.2.1 (HI y Y)).1
  have Kdif (a b : SpaceModel) : DifferentiableAt ℝ (fun y=>Kf y a b) x :=
    c30rLead14_differentiation_of_the_real_shape_field G j n x a b M J₃
      (N₂.differentiableAt (by decide))
  have Kd (i l : Ix3) : DifferentiableAt ℝ (fun y=>K y i l) x := Kdif (z i) (z l)
  have Ldif (a b : SpaceModel) : DifferentiableAt ℝ (fun y=>Lf y a b) x :=
    c30rLead14_differentiation_of_the_real_intrinsic_connection H U Uo x a b X HS HI
  have Ln (a b : SpaceModel) : Lf x a b=0 :=
    c30rLead14_intrinsic_connection_has_its_actual_normal_chart_zero H x a b HD
  have SYM (y : SpaceModel) (Y : y∈U) (a b : SpaceModel) : Kf y a b=Kf y b a :=
    actualGraph_immersion_same_shape_symmetry G j n y a b (MN y Y).2.1 (J₂ y Y)
  have MS (y : SpaceModel) (Y : y∈U) : ((H y)⁻¹*K y).trace=0 := by
    rw [←actualGraph_same_maximal_gauge_is_induced_shape_trace G j n y (MN y Y).2.1 (J₂ y Y)]
    exact (MN y Y).2.2.2.2.2
  have e₀ : e 0=n x := rfl
  have es (i : Ix3) : e i.succ=fderiv ℝ j x (z i) := rfl
  have O : ∀ a b,chartB G (j x) (e a) (e b)=normDFrame a b :=
    c30rLead14_true_normal_chart_frame_is_actually_orthonormal G j n x H0 n₀.self_of_nhds n₁.self_of_nhds M
  have Cod : ∀ l : Ix3,(∑ i : Ix3,fderiv ℝ (k i l) x (z i))=
      normActualHamiltonianRicci G (j x) e 0 l.succ :=
    c30rLead14_normal_true_raised_shape_has_its_own_Ricci_trace G j n Lf Kf H x U Uo X HS HI H0 HD
      M near J₃ (N₂.differentiableAt (by decide)) Ldif Kdif (nearU.mono SPLIT) n₁ n₀
      (fun i l=>Ln (z i) (z l)) (fun i l=>nearU.mono (fun y Y=>SYM y Y (z i) (z l)))
      (nearU.mono MS) e e₀ es O
  have kW (i : Ix3) : (fun y=>normCutPullNabla G j n y (z i))=ᶠ[𝓝 x]
      (fun y=>∑ l : Ix3,k i l y • fderiv ℝ j y (z l)) := by
    filter_upwards [nearU] with y Y
    have yy : ∀ᶠ t in 𝓝 y,t∈U := Uo.mem_nhds Y
    have ny := yy.mono (fun y Y=>(MN y Y).2.2.2.2.1)
    have oy := yy.mono (fun y Y=>(MN y Y).2.2.2.1)
    exact c30rLead14_true_shape_rows_are_the_same_Weingarten_derivative G j n H K y i
      (MN y Y).2.1 (J₂ y Y) ((N y Y).differentiableAt (by simp)) (fun _ _=>rfl) (HI y Y)
      (actualGraph_immersion_same_shape_components G j n y) oy ny
  have kr (i l : Ix3) := c30rLead14_zero_induced_metric_jet_preserves_the_actual_shape_derivative
    H K x 0 U Uo X HS HI H0 (HD 0) Kd i l
  have kre (i l : Ix3) : k i l x=K x i l := (kr i l).1
  have sp (i l : Ix3) : immersionSecond G j x (z i) (z l)=k i l x • n x := by
    rw [SPLIT x X, Ln, map_zero,zero_add,kre]; rfl
  have tr : (∑ i : Ix3,k i i x)=0 := by
    have m := MS x X
    have H₀ : H x=1 := H0
    rw [H₀,show ((1 : Matrix Ix3 Ix3 ℝ)⁻¹)=1 by simp,one_mul] at m
    calc
      _ = ∑ i : Ix3,K x i i := Finset.sum_congr rfl (fun i _=>(kr i i).1)
      _ = 0 := m
  have kS (i l : Ix3) : k i l x=k l i x := by
    rw [kre,kre]; exact SYM x X (z i) (z l)
  have vc : ContDiffAt ℝ (1+1) V (j x) := V₂
  have jc := J₂ x X
  have jn : Tendsto j (𝓝 x) (𝓝 (j x)) := jc.continuousAt.tendsto
  have mk : ∀ᶠ y in 𝓝 x,MetricConnectionAt G (j y) ∧ DifferentiableAt ℝ j y ∧
      DifferentiableAt ℝ n y ∧ DifferentiableAt ℝ V (j y) := by
    filter_upwards [nearU,jn.eventually Vn] with y Y Vy
    exact ⟨(MN y Y).2.1,(J y Y).differentiableAt (by simp),(N y Y).differentiableAt (by simp),Vy⟩
  have fc : ContDiffAt ℝ 2 f x := by
    change ContDiffAt ℝ 2 (fun y=> -chartB G (j y) (n y) (V (j y))) x
    exact ((((M.B.comp x jc).clm_apply N₂).clm_apply (vc.comp x jc))).neg
  have fp : 0<f x := future
  have fn : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ f y∧f y≠0 := by
    filter_upwards [fc.eventually (by decide),
      fc.continuousAt.eventually (Ioi_mem_nhds fp)] with y Y P
    exact ⟨Y.differentiableAt (by decide),P.ne'⟩
  let Lv := Real.sqrt (3*(I₀+2*C₀^2))
  let R := 8*A₁+32*A^2
  let B₁ := 4*Lv*C₁+16*A*Lv*C₀
  let B₂ := (16*C₂+64*A₁*C₀+192*A*C₁+512*A^2*C₀)*Lv^2
  have Lv0 : 0≤Lv := Real.sqrt_nonneg _
  have P₁ : 0≤B₁ := by dsimp only [B₁]; positivity
  have P₂ : 0≤B₂ := by dsimp only [B₂]; positivity
  have RP : 0≤R := by dsimp only [R]; positivity
  have vP : 0<v := fp
  have vu : chartB G (j x) (V (j x)) (V (j x))= -1 :=
    actualGraph_temporalObserver_unit G σ (j x) D q
  obtain ⟨v1,na,ta⟩ := c30rLead14_real_angle_controls_its_own_frame_coordinate_prices G (j x) (n x)
    (V (j x)) F Fread D S M.symm vu e e₀ O future C₀ I₀ V0 iBound
  have tn (i : Ix3) : actualGraphWrittenCoordinateBound (Lv*v) (fderiv ℝ j x (z i)) := ta i
  have VP (i : Ix3) := c30rLead14_true_ambient_observer_direction_prices G (j x) (fderiv ℝ j x (z i)) V
    M (vc.differentiableAt (by decide)) C₀ C₁ C₂ A A₁ Lv v C₀p C₁p C₂p Ap A₁p Lv0 vP.le V0 V1 V2 Γ Γ₁ (tn i)
  have a := c30rLead14_true_weighted_angle_log_jet G j n V x z k e e₀ es O M.symm vu future
    Dh Lv B₁ B₂ R Dhp Lv0 P₁ P₂ RP M mk jc N₂ vc (fun i l=>(kr i l).2.1) kW sp tr kS Cod
    fc fn gBound (VP 0).1 na tn (fun i=>(VP i).2.1) (fun i=>(VP i).2.2)
  have sN : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ j y ∧ DifferentiableAt ℝ σ (j y) :=
    (nearU.mono (fun y Y=>(J y Y).differentiableAt (by simp))).and (jn.eventually sigmaN)
  have s := c30rLead14_true_maximal_clock_lapse_price G σ j x z jc sigmaC sN (n x)
    (fun i=>k i i x) (fun i=>sp i i) tr Bs Lv v Bsp Lv0 vP.le hS tn
  have g := c30rLead14_original_clock_direction_trace_is_its_physical_gradient G σ j x z D
    (sigmaC.differentiableAt (by decide)) (jc.differentiableAt (by decide)) q e es O M.symm future
  have coord (i : Ix3) : fderiv ℝ (fun y=>fderiv ℝ (σ∘j) y (z i)) x (z i)=
      fderiv ℝ (fderiv ℝ (σ∘j)) x (z i) (z i) :=
    c30rLead14_clock_direction_second_reading (σ∘j) x (z i) (sigmaC.comp x jc)
  let Ec := 1+48*R*Lv^2+48*Dh*Lv*B₁+48*Dh*Lv*B₂
  let Sₚ := 48*Bs*Lv^2
  let Jₚ := (2*Ec+180*Ec^2)+2*(21*(2*Ec)^2)
  have ec : 0≤Ec := by dsimp only [Ec]; positivity
  have ps : 0≤Sₚ := by dsimp only [Sₚ]; positivity
  have pj : 0≤Jₚ := by dsimp only [Jₚ]; positivity
  have C' : C=Sₚ+Jₚ := by dsimp only [C,Sₚ,Jₚ,Ec,c30rLead14AmbientAnglePrice,Lv,B₁,B₂,R]; ring
  have cs : Sₚ≤C := C' ▸ le_add_of_nonneg_right pj
  have cj : Jₚ≤C := C' ▸ le_add_of_nonneg_left ps
  refine ⟨v1,g,?_,?_⟩
  · simp_rw [coord]
    exact (neg_le_neg (mul_le_mul_of_nonneg_right cs (sq_nonneg v))).trans s
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right cj (sq_nonneg v)) _).trans a

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_actual_normal_maximal_graph_pays_every_weighted_jet
