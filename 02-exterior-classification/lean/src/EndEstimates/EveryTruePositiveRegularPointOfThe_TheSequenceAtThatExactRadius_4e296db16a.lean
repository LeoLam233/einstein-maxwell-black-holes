import C30RTod6TheOnePuncturedComparisonLimitInEveryTrueSharpMetricReadsItsOwnRegularGradientAndPressureFromTheTimeAnglesOfTheOriginalRecedingFillings
import C30RTod6TheGenuineInverseMeridianOfOnePuncturedComparisonLimitProducesItsSmoothSpatialRegraphAndExactTimeMixingImmersionOnEveryTruePositiveRadius

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

/-- A price at a normalized Rindler center is a price at *each* positive
point of the true regular graph. Its center and scale are not an extra
choice: take the physical inverse radius at that regular point and its
own angular coordinates. The measured old jets are those at this center. -/
theorem c30rTod6_every_point_on_the_true_positive_regular_half_of_the_parameter_limit_is_its_own_physical_center_and_receives_the_full_uniform_gradient_and_pressure_price_there
 (Qe:ActualNormalizedErnstPotentials H)(s:ℝ)(X:E→M)(K:Cov2)(t ρ w:P→ℝ)(O:Set Ω)(Oo:IsOpen O)
 (δ κ μ ν L m M₀ A b m₀:ℝ)(kp:0<κ)(mp:0<m)(Ap:0≤A)(bp:0<b)(m₀p:0<m₀)
 (oldG:ℕ→Cov2)(oldP:ℕ→GraphSlopeField)(oldz:ℕ→E)(x:V):
 let Q:=c30rTod6TrueRegularSpatialFoot
 let U:Set P:=Ioo (0:ℝ) δ×ˢO
 let Up:Set P:=Ioo (0:ℝ) (δ/2)×ˢO
 let ε:=ρ (Q x)
 let y:Ω:=(x 1,x 2)
 let J:=fun a:V=>(ε*a 0,(y.1+ε*a 1,y.2+ε*a 2))
 let h:=fun a:V=>t (J a)/κ
 let c₀:=endUnitAxis 0
 let j:=actualGraphTiltedRepackImmersion h
 let v:=w∘Q
 let jr:=actualGraphTiltedRepackImmersion v
 let z:=j c₀
 let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
 let C:=c30rTod6PhysicalNullRelabel μ ν
 let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s) μ ν κ ε y
 let B:=actualCoordinatePull C K
 let c:=(2*Real.exp (κ*L)/κ)/Real.sqrt m
 let D:=Real.sqrt (A+c^2)
 Q x∈Up→ContDiffOn ℝ ∞ t U→ContDiffOn ℝ ∞ w Up→
 (∀p∈Up,(ρ p,p.2)∈U ∧ ρ p*Real.cosh (t (ρ p,p.2))=p.1 ∧ w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧
    ∀a∈Ioo (0:ℝ) δ, a*Real.cosh (t (a,p.2)) = p.1 → (a = ρ p))→
 |t (ε,y)/κ|≤L→ContMDiffAt NativeSpaceTimeModel STModel ∞ X (C (jr x))→
 K (C (jr x))=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) (C (jr x))→
 IsUnit (G z).det→IsUnit (B (jr x)).det→(G z).transpose=G z→(B (jr x)).transpose=B (jr x)→
 (∃T:E≃L[ℝ]E,∀a b,chartB G z a b=graphMinkowskiPair (T a) (T b))→
 (∀i k:Ix4,Tendsto (fun n=>oldG n (oldz n) i k) atTop (𝓝 (G z i k)))→
 (∀i:Ix3,Tendsto (fun n=>(oldP n) (oldz n) i) atTop (𝓝 (actualGraphVerticalPhysicalSlope h z i)))→
 (∀ᶠ n in atTop,m₀≤stationaryGraphPressure (oldG n) (oldP n) (oldz n) ∧
  m≤graphActualClockSquare (oldG n) (axisRead 0) (oldz n) ∧
  -chartB (oldG n) (oldz n) (stationaryGraphNormalCoord (oldG n) (oldP n) (oldz n))
   (graphActualTemporalObserver (oldG n) (axisRead 0) (oldz n))≤M₀)→
 chartB G z (eAxis 0) (eAxis 0)<0→b^2≤ -B (jr x) 0 0→(∀i:Ix4,|B (jr x) i i|≤A)→
 0<ε ∧ F z=jr x ∧ ‖fderiv ℝ v x‖≤3*(M₀*(D+c)/b) ∧
 (2*M₀*c)⁻¹^2≤stationaryGraphPressure B (actualGraphVerticalPhysicalSlope v) (jr x):=by
 intro Q U Up ε y J h c₀ j v jr z F C G B c D xp ts ws inv height xreg raw gd bd gy bym gl coeff slopes measured time side bound
 obtain ⟨o,atx,val,unique⟩:=inv (Q x) xp
 have ep:0<ε:=o.1.1
 have slot0:c₀ 0=1:=by simp [c₀,endUnitAxis]
 have slot1:c₀ 1=0:=by simp [c₀,endUnitAxis]
 have slot2:c₀ 2=0:=by simp [c₀,endUnitAxis]
 have jc:J c₀=(ε,y):=by simp [J,slot0,slot1,slot2]
 have jt(a:V):κ*h a=t (J a):=by change κ*(t (J a)/κ)=_;field_simp
 have qt:ContDiff ℝ ∞ Q:=c30rTod6_the_three_true_regular_spatial_slots_form_one_smooth_reader
 have c0:ContDiff ℝ ∞ (fun a:V=>a 0):=contDiff_fst.comp qt
 have c1:ContDiff ℝ ∞ (fun a:V=>a 1):=contDiff_fst.comp (contDiff_snd.comp qt)
 have c2:ContDiff ℝ ∞ (fun a:V=>a 2):=contDiff_snd.comp (contDiff_snd.comp qt)
 have js:ContDiff ℝ ∞ J:=(contDiff_const.mul c0).prodMk
   ((contDiff_const.add (contDiff_const.mul c1)).prodMk (contDiff_const.add (contDiff_const.mul c2)))
 have Uo:IsOpen U:=isOpen_Ioo.prod Oo
 have Upo:IsOpen Up:=isOpen_Ioo.prod Oo
 have jp:J c₀∈U:=by rw [jc];exact o
 have hs:ContDiffAt ℝ ∞ h c₀:=((ts.contDiffAt (Uo.mem_nhds jp)).comp c₀ js.contDiffAt).div_const _
 have vs:DifferentiableAt ℝ v x:=((ws.contDiffAt (Upo.mem_nhds xp)).comp x qt.contDiffAt).differentiableAt (by simp)
 let K₁:=fun a:V=>((J a).1*Real.cosh (κ*h a),(J a).2)
 have k₀:K₁ c₀=Q x:=by
   apply Prod.ext
   · change (J c₀).1*Real.cosh (κ*h c₀)=(Q x).1
     rw [jt,jc];exact atx
   · change (J c₀).2=(Q x).2;rw [jc];rfl
 have kC:ContinuousAt K₁ c₀:=(js.continuous.continuousAt.fst.mul
   (Real.continuous_cosh.continuousAt.comp (continuousAt_const.mul hs.continuousAt))).prodMk js.continuous.continuousAt.snd
 have near:∀ᶠ a in 𝓝 c₀,J a∈U ∧ K₁ a∈Up ∧ t (J a)=κ*h a:=
   (js.continuous.continuousAt.tendsto.eventually (Uo.mem_nhds jp)).and
    ((kC.tendsto.eventually (Upo.mem_nhds (k₀.symm ▸ xp))).and (Eventually.of_forall (fun a=>(jt a).symm)))
 have inverse:∀p∈Up,w p=ρ p*Real.sinh (t (ρ p,p.2)) ∧ ∀a∈Ioo (0:ℝ) δ, a*Real.cosh (t (a,p.2)) = p.1 → (a = ρ p):=
   fun p hp=>(inv p hp).2.2
 have same:=c30rTod5_the_same_registered_finite_meridian_and_scaled_roof_agree_throughout_the_actual_regular_regraph_germ
   h w ρ t ε κ δ y O c₀ near inverse
 have goalq:(actualAxisRepack (F z)).2=x:=by
   let q:=(actualAxisRepack (F z)).2
   obtain ⟨old0,oldr⟩:=c30rLead14_actualAxisRepack_symm_reads_all_slots (h c₀,c₀)
   have t0:axisRead 0 z=h c₀:=old0
   have zr:axisRead 1 z=1:=(oldr 0).trans slot0
   have z1:axisRead 2 z=0:=(oldr 1).trans slot1
   have z2:axisRead 3 z=0:=(oldr 2).trans slot2
   apply PiLp.ext;intro i;fin_cases i
   · change (ε*axisRead 1 z)*Real.cosh (κ*axisRead 0 z)=x 0
     rw [zr,t0,mul_one,jt,jc];exact atx
   · change y.1+ε*axisRead 2 z=x 1;rw [z1,mul_zero,add_zero]
   · change y.2+ε*axisRead 3 z=x 2;rw [z2,mul_zero,add_zero]
 have pos:F z=jr x:=by
   have v0:F z=jr ((actualAxisRepack (F z)).2):=same.self_of_nhds
   rwa [goalq] at v0
 have hL:|h c₀|≤L:=by change |t (J c₀)/κ|≤L;rw [jc];exact height
 have rx:ContMDiffAt NativeSpaceTimeModel STModel ∞ X (C (F z)):=by rw [pos];exact xreg
 have rf:K (C (F z))=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) (C (F z)):=by rw [pos];exact raw
 have dF:IsUnit (B (F z)).det:=by rw [pos];exact bd
 have yF:(B (F z)).transpose=B (F z):=by rw [pos];exact bym
 have tF:b^2≤ -B (F z) 0 0:=by rw [pos];exact side
 have bbF:∀i:Ix4,|B (F z) i i|≤A:=by rw [pos];exact bound
 obtain ⟨_,D₁,P₁⟩:=c30rTod6_the_same_punctured_parameter_limit_has_its_actual_positive_regular_gradient_and_pressure_from_the_measured_angles_of_its_own_earlier_fillings
   Qe s X K h w ρ t oldG oldP oldz c₀ μ ν κ ε L m M₀ A b δ m₀ y O m₀p kp ep mp Ap bp slot0 slot1 slot2 hL (hs.differentiableAt (by simp))
   near inverse (goalq.symm ▸ vs) rx rf gd dF gy yF gl coeff slopes measured time
   tF bbF
 refine ⟨ep,pos,?_,?_⟩
 · rwa [goalq] at D₁
 · change (2*M₀*c)⁻¹^2≤stationaryGraphPressure B (actualGraphVerticalPhysicalSlope v) (F z) at P₁
   rwa [pos] at P₁
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_point_on_the_true_positive_regular_half_of_the_parameter_limit_is_its_own_physical_center_and_receives_the_full_uniform_gradient_and_pressure_price_there
