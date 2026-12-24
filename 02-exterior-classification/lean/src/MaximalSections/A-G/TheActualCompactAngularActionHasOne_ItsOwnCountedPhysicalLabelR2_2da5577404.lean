import C30RTod5TheSameNativeConvexKillingRoomsAcrossTheirPhysicalSignedTransitionsHaveOneGlobalPotentialAndAllChartsReadTheSameAngularZeroR2
import C30RTod5TheTwoGenuineKillingMotionsOfOnePositiveConnectedAngularEndShareTheirOwnEffectiveCircleAndPhysicalVelocityFieldsR3

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.Recovery Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Aa" => ℝ×ℝ
local notation "Ia" => 𝓘(ℝ,Aa)
local notation "Ie" => 𝓘(ℝ,E₂)
local notation "It" => 𝓘(ℝ,ℝ)
local notation "FormA" => Aa →L[ℝ] Aa →L[ℝ] ℝ

/-- The generator parameter is normalized on the original angular carrier.
The area contraction and the first-jet isometry theorem refer to the
same physical action, and the counted angular cycles remove the need
to replace the true compact body by a standard sphere. -/
theorem c30rTod5_one_genuine_stationary_angular_action_has_a_common_positive_period_on_that_same_original_component
    {C : Type*} [MetricSpace C] [CompactSpace C] [LocallyPathConnectedSpace C] [PathConnectedSpace C]
    [ChartedSpace Aa C] [IsManifold Ia ∞ C]
    (base : C) (e : C→OpenPartialHomeomorph C E₂)
    (owns : ∀ i,i∈(e i).source) (conv : ∀ i,Convex ℝ (e i).target)
    (eI : ∀ i,ContMDiffOn Ie Ia ∞ (e i).symm (e i).target)
    (R : ∀ i,KNActualHorizonAngularKillingRoom (e i).target)
    (P : ℝ→C→C) (pG : ∀ s t x,P (s+t) x=P s (P t x)) (p0 : ∀ x,P 0 x=x)
    (pS : ContMDiff (ModelWithCorners.prod It Ia) Ia ∞ (fun z : ℝ×C=>P z.1 z.2))
    (read : ∀ i x,x∈(e i).source→
      HasDerivAt (fun t : ℝ=>e i (P t x)) (c30rTod5NativeAreaVelocity (R i) (e i x)) 0)
    (ε : C→ℝ) (sign : ∀ i,ε i=1∨ε i= -1)
    (J : C→C→E₂→(E₂→L[ℝ]E₂))
    (trans : ∀ i j z,z∈(e i).target → (e i).symm z∈(e j).source →
       HasFDerivAt (e j ∘ (e i).symm) (J i j z) z ∧
       0<ε i*(c30rTod5NativeAngularJacobian (J i j z)).det*ε j ∧
       c30rTod5NativeAngularGram (R i) z=(c30rTod5NativeAngularJacobian (J i j z)).transpose*
         c30rTod5NativeAngularGram (R j) (e j ((e i).symm z))*c30rTod5NativeAngularJacobian (J i j z))
    (filled : ∀ z : NativeChain C 1,nativeDel1 C z=0→∃ v : NativeChain C 2,nativeDel2 C v=z)
    (γ : C→FormA) (G : C→Aa→FormA)
    (positive : ∀ p v,v≠0→0<γ p v v) (symm : ∀ p v w,γ p v w=γ p w v)
    (metricRead : ∀ p q,q∈(chartAt Aa p).source→∀ v w,
      γ q v w=G p (chartAt Aa p q) (mfderiv Ia Ia (chartAt Aa p) q v)
        (mfderiv Ia Ia (chartAt Aa p) q w))
    (smooth : ∀ p x,x∈(chartAt Aa p).target→ContDiffAt ℝ ∞ (G p) x)
    (pIso : ∀ s q u v,γ (P s q) (mfderiv Ia Ia (P s) q u) (mfderiv Ia Ia (P s) q v)=γ q u v) :
    ∃ T>0,∀ y,P T y=y := by
  classical
  by_cases move : ∃ s x,P s x≠x
  · have PC (x : C) : ContinuousAt (fun t : ℝ=>P t x) 0 :=
      (pS.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨_,_,_,_,p,pole⟩ :=
      c30rTod5_the_original_nonround_angular_Killing_flow_has_one_true_critical_mark_from_its_own_signed_chart_potentials_and_real_filled_cycles
        base e owns conv R P p0 PC read ε sign J trans filled
    let U := e p
    let c := chartAt Aa p
    let z := U p
    have pU : p∈U.source := owns p
    have zU : z∈U.target := U.map_source pU
    have read0 : (fun t : ℝ=>U (P t p)) 0=z := by change U (P 0 p)=U p; rw [p0]
    have atp : U.symm z=p := U.left_inv pU
    have cs : ContMDiffAt Ia Ia ∞ c p := by
      change ContMDiffAt Ia Ia ∞ (extChartAt Ia p) p
      exact contMDiffAt_extChartAt
    have iS : ContMDiffAt Ie Ia ∞ U.symm z := (eI p).contMDiffAt (U.open_target.mem_nhds zU)
    have CD : DifferentiableAt ℝ (c∘U.symm) z := by
      have H : ContMDiffAt Ia Ia ∞ c (U.symm z) := atp.symm ▸ cs
      exact (H.comp z iS).contDiffAt.differentiableAt (by simp)
    have zz : DifferentiableAt ℝ (c∘U.symm) ((fun t : ℝ=>U (P t p)) 0) := read0.symm ▸ CD
    have pd : HasDerivAt (fun t : ℝ=>U (P t p)) 0 0 := pole p pU
    have dc := zz.hasFDerivAt.comp_hasDerivAt 0 pd
    have lift : (fun t : ℝ=>c (P t p)) =ᶠ[𝓝 (0:ℝ)]
        (c∘U.symm) ∘ (fun t : ℝ=>U (P t p)) := by
      have loc0 : P 0 p∈U.source := (p0 p).symm ▸ pU
      filter_upwards [(PC p).eventually (U.open_source.mem_nhds loc0)] with t T
      simp only [Function.comp_apply,U.left_inv T]
    have pole' : deriv (fun t : ℝ=>chartAt Aa p (P t p)) 0=0 := by
      simpa only [c,map_zero] using (dc.congr_of_eventuallyEq lift).deriv
    have pc : IsConnected (univ : Set C) := isConnected_univ
    have comm (s t : ℝ) (x : C) : P s (P t x)=P t (P s x) := by
      rw [←pG,add_comm,pG]
    obtain ⟨a,k,Z,ap,_,_,_,_,_,flows,period,_⟩ :=
      c30rTod5_the_two_actual_angular_Killing_actions_have_one_effective_circle_and_exact_native_velocity_multipliers
        pc γ G positive symm metricRead smooth P P pG pG p0 p0 pS pS pIso pIso comm move p pole'
    have twoPi : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
    let T := (2*Real.pi)/a
    have roots : ∀ y,Z (2*Real.pi) y=y := (period (2*Real.pi)).mpr ⟨1,by simp⟩
    refine ⟨T,div_pos twoPi ap,fun y=>?_⟩
    have hz : a*T=2*Real.pi := by dsimp only [T]; field_simp [ap.ne']
    rw [(flows T y).1,hz]
    exact roots y
  · refine ⟨1,zero_lt_one,fun y=>?_⟩
    by_contra h
    exact move ⟨1,y,h⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_one_genuine_stationary_angular_action_has_a_common_positive_period_on_that_same_original_component