import C30RTod5OneActualSmoothAngularIsometryWritesItsOwnConvexRoomsAndExactMetricTransitionsR5
import C30RTod5TheGenuineAngularJacobianSignCocycleGetsItsTrueCompatibleOrientationFromTheSameOriginalModTwoFillingsR3
import C30RTod5TheActualCompactAngularActionHasOneGenuinePositiveReturnOnItsOwnCountedPhysicalLabelR2
import C30RTod5TheTruePositiveAngularChartChangesTransportTheSamePhysicalAreaContractionWithoutASecondFormR2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.Recovery EMClassification.Tod3.RestHarmonic EMClassification.Tod3.SpinObstruction EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "A₂" => EuclideanSpace ℝ (Fin 2)
local notation "IA" => modelWithCornersSelf ℝ A₂
local notation "IC" => 𝓘(ℝ,ℝ×ℝ)

/-- Identifying both angular writers with one original tangent metric
pays the actual matrix overlap, including the off-diagonal coefficient.
The same derivative is the one to which the radial-quotient orientation
applies. No independent metric, velocity, or reoriented chart is chosen. -/
private theorem theOriginalMeasuredAngularGramInTheSameCircleMarkRooms
    {C : Type*} [TopologicalSpace C] [ChartedSpace (ℝ×ℝ) C] [IsManifold IC ∞ C]
    (e : C→OpenPartialHomeomorph C A₂)
    (ec : ∀ i,ContMDiffOn IC IA ∞ (e i) (e i).source)
    (ic : ∀ i,ContMDiffOn IA IC ∞ (e i).symm (e i).target)
    (γ : C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)
    (R : ∀ i, KNActualHorizonAngularKillingRoom (e i).target)
    (read : ∀ i z,z∈(e i).target→∀ k l,
      let D := mfderiv IA IC (e i).symm z
      c30rTod5NativeAngularGram (R i) z k l=
        γ ((e i).symm z) (D (knActualAngularAxis k)) (D (knActualAngularAxis l))) :
    ∀ i j z,z∈(e i).target→(e i).symm z∈(e j).source→
      let J := fderiv ℝ (e j ∘ (e i).symm) z
      HasFDerivAt (e j ∘ (e i).symm) J z ∧
      c30rTod5NativeAngularGram (R i) z=(c30rTod5NativeAngularJacobian J).transpose*
        c30rTod5NativeAngularGram (R j) (e j ((e i).symm z))*c30rTod5NativeAngularJacobian J := by
  intro i j z Z Y J
  let E := e i
  let F := e j
  let T := F∘E.symm
  let x := E.symm z
  let y := F x
  have yT : y∈F.target := F.map_source Y
  have old : F.symm y=x := F.left_inv Y
  have mE : ContMDiffAt IA IC ∞ E.symm z := (ic i).contMDiffAt (E.open_target.mem_nhds Z)
  have mF : ContMDiffAt IC IA ∞ F x := (ec j).contMDiffAt (F.open_source.mem_nhds Y)
  have Tm : ContMDiffAt IA IA ∞ T z := mF.comp z mE
  have dJ : HasFDerivAt T J z :=
    ((contMDiffAt_iff_contDiffAt.mp Tm).differentiableAt (by simp)).hasFDerivAt
  have jM : HasMFDerivAt IA IA T z J := hasMFDerivAt_iff_hasFDerivAt.mpr dJ
  refine ⟨dJ,?_⟩
  let U : A₂→L[ℝ](ℝ×ℝ) := mfderiv IA IC E.symm z
  let V : A₂→L[ℝ](ℝ×ℝ) := mfderiv IA IC F.symm y
  have fM : HasMFDerivAt IA IC F.symm y V :=
    (((ic j).contMDiffAt (F.open_target.mem_nhds yT)).mdifferentiableAt (by simp)).hasMFDerivAt
  have tr : E.symm=ᶠ[𝓝 z] F.symm∘T := by
    filter_upwards [mE.continuousAt.eventually (F.open_source.mem_nhds Y)] with w W
    exact (F.left_inv W).symm
  have h : U=V.comp J := ((fM.comp z jM).congr_of_eventuallyEq tr).mfderiv
  let a := knActualAngularAxis
  have readA (w : A₂) : w=w 0•a 0+w 1•a 1 := by
    ext k
    fin_cases k <;> simp [a,knActualAngularAxis,EuclideanSpace.single_apply]
  have panel (k l : Fin 2) :
    γ x (V (J (a k))) (V (J (a l)))=
      (∑ q : Fin 2,(∑ p : Fin 2,(J (a k)) p*γ x (V (a p)) (V (a q)))*(J (a l)) q) := by
    conv_lhs =>
      rw [readA (J (a k)),readA (J (a l))]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      Fin.sum_univ_two]
    ring
  ext k l
  change c30rTod5NativeAngularGram (R i) z k l =
    ((c30rTod5NativeAngularJacobian J).transpose*c30rTod5NativeAngularGram (R j) y*
      c30rTod5NativeAngularJacobian J) k l
  have r (p q : Fin 2) : c30rTod5NativeAngularGram (R j) y p q=γ x (V (a p)) (V (a q)) := by
    rw [read j y yT p q]
    change γ (F.symm y) (V (a p)) (V (a q))=γ x (V (a p)) (V (a q))
    rw [old]
  rw [read i z Z k l]
  change γ x (U (a k)) (U (a l))=_
  rw [h]
  simp only [ContinuousLinearMap.comp_apply,Matrix.mul_apply,Matrix.transpose_apply]
  simp_rw [r]
  exact panel k l

variable {C : Type*} [MetricSpace C] [ChartedSpace (ℝ×ℝ) C]
  [IsManifold IC ∞ C] [CompactSpace C] [LocallyPathConnectedSpace C] [PathConnectedSpace C]

private theorem onePhysicalChargedAngularIsometryHasItsOwnTrueZero
    (center : C) (P : ℝ→C→C) (P₀ : ∀ x,P 0 x=x)
    (P_add : ∀ s t x,P (s+t) x=P s (P t x))
    (flow : ContMDiff (RModel.prod IC) IC ∞ (fun z : ℝ×C=>P z.1 z.2))
    (γ : C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ) (g : C→(ℝ×ℝ)→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)
    (iso : ∀ t x,∀ v w : TangentSpace IC x,
      γ (P t x) (mfderiv IC IC (P t) x v) (mfderiv IC IC (P t) x w)=γ x v w)
    (back : ∀ i z,z∈(chartAt (ℝ×ℝ) i).target→∀ v w,
      γ ((chartAt (ℝ×ℝ) i).symm z) (mfderiv IC IC (chartAt (ℝ×ℝ) i).symm z v)
        (mfderiv IC IC (chartAt (ℝ×ℝ) i).symm z w)=g i z v w)
    (sym : ∀ x v w,γ x v w=γ x w v)
    (positive : ∀ x v,v≠0→0<γ x v v)
    (smooth : ∀ i z,z∈(chartAt (ℝ×ℝ) i).target→∀ v w,ContDiffAt ℝ ∞ (fun a=>g i a v w) z)
    (filled : ∀ z : NativeChain C 1,nativeDel1 C z=0→∃ v : NativeChain C 2,nativeDel2 C v=z) :
    ∃p:C,deriv (fun t:ℝ=>chartAt (ℝ×ℝ) p (P t p)) 0=0 := by
  obtain ⟨e,owns,conv,eF,eB,R,velocity,gram,read,gs⟩ :=
    EMClassification.C30RSeatEnds.c30rTod5_the_same_product_angular_flow_produces_full_original_convex_rooms_in_their_euclidean_columns
      P P₀ flow γ g iso back sym positive smooth
  obtain ⟨ε,unit,sign⟩ :=
    c30rTod5_the_original_angular_gram_charts_get_compatible_true_handedness_from_the_same_native_mod_two_cycles
      center e owns (fun i=>(conv i).isPreconnected) eF eB filled
  let J := fun (i j : C) z=> fderiv ℝ (e j∘(e i).symm) z
  have trans (i j : C) (z : A₂) (Z : z∈(e i).target) (Y : (e i).symm z∈(e j).source) :
      HasFDerivAt (e j∘(e i).symm) (J i j z) z ∧
      0<ε i*(c30rTod5NativeAngularJacobian (J i j z)).det*ε j ∧
      c30rTod5NativeAngularGram (R i) z=(c30rTod5NativeAngularJacobian (J i j z)).transpose*
        c30rTod5NativeAngularGram (R j) (e j ((e i).symm z))*c30rTod5NativeAngularJacobian (J i j z) := by
    obtain ⟨D,G⟩:= theOriginalMeasuredAngularGramInTheSameCircleMarkRooms e eF eB γ R gram i j z Z Y
    exact ⟨D,sign i j z Z Y,G⟩
  have PC (x : C) : ContinuousAt (fun t : ℝ=>P t x) 0 :=
    (flow.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  obtain ⟨_,_,_,_,p,pole⟩ :=
    c30rTod5_the_original_nonround_angular_Killing_flow_has_one_true_critical_mark_from_its_own_signed_chart_potentials_and_real_filled_cycles
      center e owns conv R P P₀ PC velocity ε unit J trans filled
  let U := e p
  let c := chartAt (ℝ×ℝ) p
  let z := U p
  have pU : p∈U.source := owns p
  have zU : z∈U.target := U.map_source pU
  have read0 : (fun t : ℝ=>U (P t p)) 0=z := by change U (P 0 p)=U p; rw [P₀]
  have atp : U.symm z=p := U.left_inv pU
  have cs : ContMDiffAt IC IC ∞ c p := by
    change ContMDiffAt IC IC ∞ (extChartAt IC p) p
    exact contMDiffAt_extChartAt
  have iS : ContMDiffAt IA IC ∞ U.symm z := (eB p).contMDiffAt (U.open_target.mem_nhds zU)
  have CD : DifferentiableAt ℝ (c∘U.symm) z := by
    have H : ContMDiffAt IC IC ∞ c (U.symm z) := atp.symm ▸ cs
    exact (H.comp z iS).contDiffAt.differentiableAt (by simp)
  have zz : DifferentiableAt ℝ (c∘U.symm) ((fun t : ℝ=>U (P t p)) 0) := read0.symm ▸ CD
  have pd : HasDerivAt (fun t : ℝ=>U (P t p)) 0 0 := pole p pU
  have dc := zz.hasFDerivAt.comp_hasDerivAt 0 pd
  have lift : (fun t : ℝ=>c (P t p)) =ᶠ[𝓝 (0:ℝ)]
      (c∘U.symm) ∘ (fun t : ℝ=>U (P t p)) := by
    have loc0 : P 0 p∈U.source := (P₀ p).symm ▸ pU
    filter_upwards [(PC p).eventually (U.open_source.mem_nhds loc0)] with t T
    simp only [Function.comp_apply,U.left_inv T]
  have pole' : deriv (fun t : ℝ=>chartAt (ℝ×ℝ) p (P t p)) 0=0 := by
    simpa only [c,map_zero] using (dc.congr_of_eventuallyEq lift).deriv
  exact ⟨p,pole'⟩
theorem the_true_stationary_and_material_angular_motions_of_one_positive_compact_charged_screen_generate_one_effective_physical_circle_or_are_both_stationary
    (center : C) (P Q : ℝ→C→C) (P₀ : ∀ x,P 0 x=x)
    (P_add : ∀ s t x,P (s+t) x=P s (P t x))
    (flow : ContMDiff (RModel.prod IC) IC ∞ (fun z : ℝ×C=>P z.1 z.2))
    (γ : C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ) (g : C→(ℝ×ℝ)→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)
    (iso : ∀ t x,∀ v w : TangentSpace IC x,
      γ (P t x) (mfderiv IC IC (P t) x v) (mfderiv IC IC (P t) x w)=γ x v w)
    (back : ∀ i z,z∈(chartAt (ℝ×ℝ) i).target→∀ v w,
      γ ((chartAt (ℝ×ℝ) i).symm z) (mfderiv IC IC (chartAt (ℝ×ℝ) i).symm z v)
        (mfderiv IC IC (chartAt (ℝ×ℝ) i).symm z w)=g i z v w)
    (sym : ∀ x v w,γ x v w=γ x w v)
    (positive : ∀ x v,v≠0→0<γ x v v)
    (smooth : ∀ i z,z∈(chartAt (ℝ×ℝ) i).target→∀ v w,ContDiffAt ℝ ∞ (fun a=>g i a v w) z)
    (Q₀:∀x,Q 0 x=x)(Q_add:∀s t x,Q (s+t) x=Q s (Q t x))
    (Qs:ContMDiff (RModel.prod IC) IC ∞ (fun z:ℝ×C=>Q z.1 z.2))
    (QI:∀s x u v,γ (Q s x) (mfderiv IC IC (Q s) x u) (mfderiv IC IC (Q s) x v)=γ x u v)
    (comm:∀s t x,P s (Q t x)=Q t (P s x))
    (filled : ∀ z : NativeChain C 1,nativeDel1 C z=0→∃ v : NativeChain C 2,nativeDel2 C v=z) :
    (∀s x,P s x=x ∧ Q s x=x) ∨ ∃(Ω k:ℝ)(Z:ℝ→C→C),
     (0<Ω ∨ 0<k) ∧ (∀s t x,Z (s+t) x=Z s (Z t x)) ∧ (∀x,Z 0 x=x) ∧
     ContMDiff (RModel.prod IC) IC ∞ (fun z:ℝ×C=>Z z.1 z.2) ∧
     (∀t x u v,γ (Z t x) (mfderiv IC IC (Z t) x u) (mfderiv IC IC (Z t) x v)=γ x u v) ∧
     (∀t,(∀x,Z t x=x)↔∃n:ℤ,t=(n:ℝ)*(2*Real.pi)) ∧
     (∀t x,P t x=Z (Ω*t) x ∧ Q t x=Z (k*t) x) ∧
     ∀x,(mfderiv RModel IC (fun t=>P t x) 0 (1:ℝ) : ℝ×ℝ)=Ω • (mfderiv RModel IC (fun t=>Z t x) 0 (1:ℝ) : ℝ×ℝ) ∧
       (mfderiv RModel IC (fun t=>Q t x) 0 (1:ℝ) : ℝ×ℝ)=k • (mfderiv RModel IC (fun t=>Z t x) 0 (1:ℝ) : ℝ×ℝ) := by
  classical
  obtain ⟨_,_,_,_,_,_,_,_,read,gs⟩ :=
    EMClassification.C30RSeatEnds.c30rTod5_the_same_product_angular_flow_produces_full_original_convex_rooms_in_their_euclidean_columns
      P P₀ flow γ g iso back sym positive smooth
  by_cases pp:∃s x,P s x≠x
  · right
    obtain ⟨p,pole⟩:=onePhysicalChargedAngularIsometryHasItsOwnTrueZero center P P₀ P_add flow γ g iso back sym positive smooth filled
    obtain ⟨a,k,Z,ap,_,grp,init,zs,iz,part,period,velocities⟩:=c30rTod5_the_two_actual_angular_Killing_actions_have_one_effective_circle_and_exact_native_velocity_multipliers
      isConnected_univ γ g positive sym read gs P Q P_add Q_add P₀ Q₀ flow Qs iso QI comm pp p pole
    exact ⟨a,a*k,Z,Or.inl ap,grp,init,zs,iz,period,part,velocities⟩
  · by_cases qq:∃s x,Q s x≠x
    · right
      obtain ⟨p,pole⟩:=onePhysicalChargedAngularIsometryHasItsOwnTrueZero center Q Q₀ Q_add Qs γ g QI back sym positive smooth filled
      obtain ⟨a,k,Z,ap,_,grp,init,zs,iz,part,period,velocities⟩:=c30rTod5_the_two_actual_angular_Killing_actions_have_one_effective_circle_and_exact_native_velocity_multipliers
        isConnected_univ γ g positive sym read gs Q P Q_add P_add Q₀ P₀ Qs flow QI iso (fun s t x=>(comm t s x).symm) qq p pole
      exact ⟨a*k,a,Z,Or.inr ap,grp,init,zs,iz,period,fun t x=>⟨(part t x).2,(part t x).1⟩,fun x=>⟨(velocities x).2,(velocities x).1⟩⟩
    · left;intro t x
      exact ⟨by by_contra f;exact pp ⟨t,x,f⟩,by by_contra f;exact qq ⟨t,x,f⟩⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_true_stationary_and_material_angular_motions_of_one_positive_compact_charged_screen_generate_one_effective_physical_circle_or_are_both_stationary
