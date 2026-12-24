import TOD4_DEGENERATE_END_ACTUAL_NH_LABEL_DRIFT_SCALAR_SMOOTH_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open Tod3.SpinWeak Tod3.SpinCompactness
open scoped Topology ContDiff ENNReal BigOperators Interval
noncomputable section
set_option autoImplicit false

local notation "P₂" => ℝ×ℝ

def c30rTod5AngularLabelAxis (i : Fin 2) : P₂ := (cubeCoordinate i.castSucc).1

def c30rTod5AngularLabelDerivative (i : Fin 2) (f : P₂→ℝ) (x : P₂) : ℝ :=
  fderiv ℝ f x (c30rTod5AngularLabelAxis i)

def c30rTod5AngularLabelDivergence (a : Fin 2→Fin 2→P₂→ℝ) (f : P₂→ℝ) (x : P₂) : ℝ :=
  ∑ i,∑ j,c30rTod5AngularLabelDerivative i (fun y=>a i j y*c30rTod5AngularLabelDerivative j f y) x

def c30rTod5AngularLabelDrift (b : Fin 2→P₂→ℝ) (f : P₂→ℝ) (x : P₂) : ℝ :=
  ∑ i,c30rTod5AngularLabelDerivative i f x*b i x

private def extendAngularPrincipal (d : ℝ) (a : Fin 2→Fin 2→P₂→ℝ)
    (i j : Fin 3) (x : CubePoint) : ℝ :=
  Fin.lastCases (Fin.lastCases d (fun _=>0) j)
    (fun i'=>Fin.lastCases 0 (fun j'=>a i' j' x.1) j) i

private def extendAngularDrift (b : Fin 2→P₂→ℝ) (i : Fin 3) (x : CubePoint) : ℝ :=
  Fin.lastCases 0 (fun j=>b j x.1) i

private def angularTestSlice (f : CubePoint→ℝ) (t : ℝ) : P₂→ℝ := fun z=>f (z,t)

private theorem liftedRoom_slice_smooth_support
    (U : Opens P₂) (V : Opens ℝ) (f : CubePoint→ℝ)
    (F : SmoothLocalTest (⟨(U : Set P₂) ×ˢ (V : Set ℝ),U.isOpen.prod V.isOpen⟩ : Opens CubePoint) f)
    (t : ℝ) :
    ContDiff ℝ ∞ (angularTestSlice f t) ∧ HasCompactSupport (angularTestSlice f t) ∧
      tsupport (angularTestSlice f t)⊆U := by
  let j : P₂→CubePoint := fun z=>(z,t)
  have J : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have inc : tsupport (angularTestSlice f t)⊆j⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport f).preimage J.continuous)
    intro y Y
    exact subset_tsupport f (show j y∈Function.support f from Y)
  have K : IsCompact (Prod.fst '' tsupport f) := F.2.1.image continuous_fst
  refine ⟨F.1.comp J,K.of_isClosed_subset (isClosed_tsupport _) ?_,?_⟩
  · exact fun z Z=>⟨j z,inc Z,rfl⟩
  · exact fun z Z=>(F.2.2 (inc Z)).1

private theorem label_slice_direction_is_same_physical_direction
    (f : CubePoint→ℝ) (F : ContDiff ℝ ∞ f) (z : P₂) (t : ℝ) (i : Fin 2) :
    c30rTod5AngularLabelDerivative i (angularTestSlice f t) z=chartDirectional (cubeCoordinate i.castSucc) f (z,t) := by
  let L : P₂→L[ℝ]CubePoint := ContinuousLinearMap.inl ℝ P₂ ℝ
  have D : HasFDerivAt (fun y : P₂=>(y,t)) L z := by
    have h : HasFDerivAt (fun y : P₂=>(0,t)+L y) L z := L.hasFDerivAt.const_add (0,t)
    exact h.congr_of_eventuallyEq (Eventually.of_forall (fun y=>by
      change (y,t)=(0,t)+(y,0)
      simp))
  have E := ((F.differentiable (by simp) (z,t)).hasFDerivAt.comp z D).fderiv
  change fderiv ℝ (f ∘ fun y : P₂=>(y,t)) z (c30rTod5AngularLabelAxis i)=_
  rw [E]
  have col : L (c30rTod5AngularLabelAxis i)=cubeCoordinate i.castSucc := by fin_cases i <;> rfl
  change fderiv ℝ f (z,t) (L (c30rTod5AngularLabelAxis i))=_
  rw [col]
  rfl

private theorem time_slice_direction_is_last_cube_direction
    (f : CubePoint→ℝ) (F : ContDiff ℝ ∞ f) (z : P₂) (t : ℝ) :
    deriv (fun t=>f (z,t)) t=chartDirectional (cubeCoordinate (Fin.last 2)) f (z,t) := by
  let L : ℝ→L[ℝ]CubePoint := ContinuousLinearMap.inr ℝ P₂ ℝ
  have D : HasFDerivAt (fun r : ℝ=>(z,r)) L t := by
    have h : HasFDerivAt (fun r : ℝ=>(z,0)+L r) L t := L.hasFDerivAt.const_add (z,0)
    exact h.congr_of_eventuallyEq (Eventually.of_forall (fun r=>by
      change (z,r)=(z,0)+(0,r)
      simp))
  exact (((F.differentiable (by simp) (z,t)).hasFDerivAt.comp t D).hasDerivAt).deriv

private theorem lifted_principal_smooth (d : ℝ) (a : Fin 2→Fin 2→P₂→ℝ)
    (A : ∀ i j,ContDiff ℝ ∞ (a i j)) :
    ∀ i j,ContDiff ℝ ∞ (extendAngularPrincipal d a i j) := by
  intro i
  refine Fin.lastCases (motive := fun i=>∀ j,ContDiff ℝ ∞ (extendAngularPrincipal d a i j)) ?_ (fun i'=>?_) i
  · intro j
    refine Fin.lastCases (motive := fun j=>ContDiff ℝ ∞ (extendAngularPrincipal d a (Fin.last 2) j)) ?_ (fun j'=>?_) j
    · rw [show extendAngularPrincipal d a (Fin.last 2) (Fin.last 2)=(fun _ : CubePoint=>d) from funext (fun _=>by simp only [extendAngularPrincipal,Fin.lastCases_last,Fin.lastCases_castSucc])]
      exact contDiff_const
    · rw [show extendAngularPrincipal d a (Fin.last 2) j'.castSucc=(fun _ : CubePoint=>(0:ℝ)) from funext (fun _=>by simp only [extendAngularPrincipal,Fin.lastCases_last,Fin.lastCases_castSucc])]
      exact contDiff_const
  · intro j
    refine Fin.lastCases (motive := fun j=>ContDiff ℝ ∞ (extendAngularPrincipal d a i'.castSucc j)) ?_ (fun j'=>?_) j
    · rw [show extendAngularPrincipal d a i'.castSucc (Fin.last 2)=(fun _ : CubePoint=>(0:ℝ)) from funext (fun _=>by simp only [extendAngularPrincipal,Fin.lastCases_last,Fin.lastCases_castSucc])]
      exact contDiff_const
    · rw [show extendAngularPrincipal d a i'.castSucc j'.castSucc=(fun x : CubePoint=>a i' j' x.1) from funext (fun _=>by simp only [extendAngularPrincipal,Fin.lastCases_last,Fin.lastCases_castSucc])]
      exact (A i' j').comp (ContinuousLinearMap.fst ℝ P₂ ℝ).contDiff

private theorem lifted_drift_smooth (b : Fin 2→P₂→ℝ) (B : ∀ i,ContDiff ℝ ∞ (b i)) :
    ∀ i,ContDiff ℝ ∞ (extendAngularDrift b i) := by
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · exact contDiff_const
  · rw [show extendAngularDrift b j.castSucc=(fun x : CubePoint=>b j x.1) from funext (fun _=>by simp [extendAngularDrift])]
    exact (B j).comp (ContinuousLinearMap.fst ℝ P₂ ℝ).contDiff

private theorem sameCubeDirectionalConstantZero (w x : CubePoint) :
    chartDirectional w (fun _=>0) x=0 := by
  change fderiv ℝ (fun _ : CubePoint=>(0:ℝ)) x w=0
  rw [(hasFDerivAt_const (c:=(0:ℝ)) x).fderiv]
  rfl

private theorem lifted_angular_block_has_the_original_two_slot_operator
    (a : Fin 2→Fin 2→P₂→ℝ) (A : ∀ i j,ContDiff ℝ ∞ (a i j))
    (p : CubePoint→ℝ) (P : ContDiff ℝ ∞ p) (z : P₂) (t : ℝ) (d : ℝ) :
    chartDivergenceScalar (extendAngularPrincipal d a) p (z,t)=
      c30rTod5AngularLabelDivergence a (angularTestSlice p t) z+
        chartDirectional (cubeCoordinate (Fin.last 2))
          (fun y=>d*chartDirectional (cubeCoordinate (Fin.last 2)) p y) (z,t) := by
  have row (i j : Fin 2) :
      chartDirectional (cubeCoordinate i.castSucc)
        (fun x=>a i j x.1*chartDirectional (cubeCoordinate j.castSucc) p x) (z,t)=
      c30rTod5AngularLabelDerivative i (fun y=>a i j y*c30rTod5AngularLabelDerivative j (angularTestSlice p t) y) z := by
    let f : CubePoint→ℝ := fun x=>a i j x.1*chartDirectional (cubeCoordinate j.castSucc) p x
    have F : ContDiff ℝ ∞ f :=
      ((A i j).comp (ContinuousLinearMap.fst ℝ P₂ ℝ).contDiff).mul (smooth_chartDirectional P _)
    have E : angularTestSlice f t=(fun y=>a i j y*c30rTod5AngularLabelDerivative j (angularTestSlice p t) y) := by
      funext y
      change a i j y*chartDirectional (cubeCoordinate j.castSucc) p (y,t)=_
      rw [label_slice_direction_is_same_physical_direction p P]
    exact (label_slice_direction_is_same_physical_direction f F z t i).symm.trans (congrArg (fun f=>c30rTod5AngularLabelDerivative i f z) E)
  unfold chartDivergenceScalar c30rTod5AngularLabelDivergence
  simp only [Fin.sum_univ_castSucc (n:=2)] at ⊢
  simp only [extendAngularPrincipal,Fin.lastCases_last,Fin.lastCases_castSucc,zero_mul,
    sameCubeDirectionalConstantZero,Finset.sum_const_zero,add_zero,zero_add] at ⊢
  congr 1
  exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>row i j))

private theorem lifted_angular_drift_keeps_its_true_two_test_slots
    (b : Fin 2→P₂→ℝ) (u : P₂→ℝ) (p : CubePoint→ℝ) (P : ContDiff ℝ ∞ p) (z : P₂) (t : ℝ) :
    firstOrderTestLoad 0 (fun i x=>extendAngularDrift b i x*u x.1) p (z,t)=
      c30rTod5AngularLabelDrift b (angularTestSlice p t) z*u z := by
  unfold firstOrderTestLoad c30rTod5AngularLabelDrift
  simp only [Pi.zero_apply,mul_zero,zero_add,Fin.sum_univ_castSucc (n:=2),
    extendAngularDrift,Fin.lastCases_last,Fin.lastCases_castSucc,zero_mul,add_zero,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _=>by rw [label_slice_direction_is_same_physical_direction p P];ring)

private theorem added_unit_direction_has_no_distributional_charge
    (U : Opens P₂) (p : CubePoint→ℝ)
    (P : SmoothLocalTest (⟨(U : Set P₂) ×ˢ Ioo (0:ℝ) 1,U.isOpen.prod isOpen_Ioo⟩ : Opens CubePoint) p)
    (z : P₂) :
    ∫ t,chartDirectional (cubeCoordinate (Fin.last 2))
      (chartDirectional (cubeCoordinate (Fin.last 2)) p) (z,t)=0 := by
  let k := cubeCoordinate (Fin.last 2)
  let q := chartDirectional k p
  let w := chartDirectional k q
  have Q : SmoothLocalTest _ q := P.directional k
  have W : SmoothLocalTest _ w := Q.directional k
  have qz (t : ℝ) (T : t∉Ioo (0:ℝ) 1) : q (z,t)=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>T (Q.2.2 h).2)
  have wz (t : ℝ) (T : t∉Ioc (0:ℝ) 1) : w (z,t)=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>T ⟨(W.2.2 h).2.1,(W.2.2 h).2.2.le⟩)
  have q0 := qz 0 (by simp)
  have q1 := qz 1 (by simp)
  have D : deriv (fun t=>q (z,t))=(fun t=>w (z,t)) :=
    funext (time_slice_direction_is_last_cube_direction q Q.1 z)
  have QS : ContDiff ℝ ∞ (fun t=>q (z,t)) := Q.1.comp (contDiff_const.prodMk contDiff_id)
  have WS : Continuous (fun t=>w (z,t)) := W.1.continuous.comp (continuous_const.prodMk continuous_id)
  have A := intervalIntegral.integral_deriv_eq_sub' (a:=0) (b:=1)
    (fun t=>q (z,t)) D (fun t _=>QS.differentiable (by simp) t) WS.continuousOn
  have E : (Ioc (0:ℝ) 1).indicator (fun t=>w (z,t))=(fun t=>w (z,t)) := by
    funext t
    by_cases T : t∈Ioc (0:ℝ) 1
    · simp [T]
    · simp [T,wz t T]
  change ∫ t,w (z,t)=0
  rw [←E,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le zero_le_one,A,q0,q1,sub_self]

/-- A true two-dimensional distributional density with the original
angular elliptic principal and drift rows is smooth in its actual
angle space. The temporary third direction is an identity block;
its compactly supported test contributes exactly zero, and the
returned density is a.e. the very same physical two-dimensional scalar. -/
theorem c30rTod5_the_original_two_dimensional_angular_weak_density_has_its_own_smooth_local_representative
    (U : Opens P₂) (x : P₂) (xU : x∈U)
    (a : Fin 2→Fin 2→P₂→ℝ) (b : Fin 2→P₂→ℝ)
    (A : ∀ i j,ContDiff ℝ ∞ (a i j)) (B : ∀ i,ContDiff ℝ ∞ (b i))
    (sym : ∀ y∈U,∀ i j,a i j y=a j i y)
    (c : ℝ) (cp : 0<c) (c1 : c≤1)
    (ell : ∀ y∈U,∀ v : Fin 2→ℝ,c*(∑ i,v i^2)≤∑ i,∑ j,a i j y*v i*v j)
    (u : P₂→ℝ) (u2 : MemLp u 2 ((volume : Measure P₂).restrict U))
    (weak : ∀ p : P₂→ℝ,ContDiff ℝ ∞ p→HasCompactSupport p→tsupport p⊆U→
      (∫ y,(c30rTod5AngularLabelDivergence a p y-c30rTod5AngularLabelDrift b p y)*u y)=0) :
    ∃ W : Opens P₂,x∈W ∧ (W : Set P₂)⊆U ∧
      ∃ r : P₂→ℝ,ContDiffOn ℝ ∞ r W ∧ r=ᵐ[(volume : Measure P₂).restrict W] u := by
  let I : Set ℝ := Ioo 0 1
  let Ω : Opens CubePoint := ⟨(U : Set P₂) ×ˢ I,U.isOpen.prod isOpen_Ioo⟩
  let μ : Measure P₂ := volume
  let ν : Measure ℝ := volume
  let a₀ := extendAngularPrincipal 0 a
  let a₁ := extendAngularPrincipal 1 a
  let b₁ := extendAngularDrift b
  let v := fun x : CubePoint=>u x.1
  have μΩ : cubeLebesgue.restrict Ω=(μ.restrict U).prod (ν.restrict I) := by
    rw [Measure.prod_restrict]
    rfl
  letI : IsProbabilityMeasure (ν.restrict I) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; change volume (Ioo (0:ℝ) 1)=1
    simp⟩
  have MP : MeasurePreserving (Prod.fst : CubePoint→P₂) ((μ.restrict U).prod (ν.restrict I)) (μ.restrict U) :=
    measurePreserving_fst
  have v2 : MemLp v 2 (cubeLebesgue.restrict Ω) := by
    rw [μΩ]
    exact u2.comp_measurePreserving MP
  have loc : LocallyIntegrableOn v Ω cubeLebesgue :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (v2.locallyIntegrable (by norm_num))
  have As₀ := lifted_principal_smooth 0 a A
  have As₁ := lifted_principal_smooth 1 a A
  have Bs := lifted_drift_smooth b B
  have sym₁ (y : CubePoint) (Y : y∈Ω) (i j : Fin 3) : a₁ i j y=a₁ j i y := by
    revert j
    refine Fin.lastCases ?_ (fun i'=>?_) i <;> intro j <;>
      refine Fin.lastCases ?_ (fun j'=>?_) j <;>
      simp [a₁,extendAngularPrincipal,sym y.1 Y.1]
  have ell₁ (y : CubePoint) (Y : y∈Ω) (w : Fin 3→ℝ) :
      c*writtenEllipticNorm w≤writtenEllipticEnergy (fun i j=>a₁ i j y) w := by
    have H := ell y.1 Y.1 (fun i=>w i.castSucc)
    have L := mul_le_mul_of_nonneg_right c1 (sq_nonneg (w (Fin.last 2)))
    unfold writtenEllipticNorm writtenEllipticEnergy
    simp only [Fin.sum_univ_castSucc (n:=2), a₁,extendAngularPrincipal,Fin.lastCases_last,Fin.lastCases_castSucc,
      zero_mul,one_mul,mul_zero,Finset.sum_const_zero,add_zero,zero_add,←pow_two] at ⊢
    rw [mul_add]
    exact add_le_add H (by simpa using L)
  have vw : weakChartDivergenceEquation cubeLebesgue Ω a₁ v 0 (fun i y=>b₁ i y*v y) := by
    intro p P
    let K := fun y : CubePoint=>chartDivergenceScalar a₀ p y*v y
    let D := firstOrderTestLoad 0 (fun i y=>b₁ i y*v y) p
    let X := fun y : CubePoint=>
      chartDirectional (cubeCoordinate (Fin.last 2)) (chartDirectional (cubeCoordinate (Fin.last 2)) p) y*v y
    have Kint : Integrable K cubeLebesgue := (chart_divergence_test a₀ As₀ P).integrable_mul loc
    have Dint : Integrable D cubeLebesgue :=
      local_firstOrderTestLoad_integrable P
        ((integrable_zero CubePoint ℝ cubeLebesgue).locallyIntegrable.locallyIntegrableOn (Ω : Set CubePoint))
        (fun i=>loc.continuousOn_mul (Bs i).continuous.continuousOn Ω.isOpen.isLocallyClosed)
    have Xint : Integrable X cubeLebesgue :=
      ((P.directional (cubeCoordinate (Fin.last 2))).directional (cubeCoordinate (Fin.last 2))).integrable_mul loc
    have eK (y : P₂) (t : ℝ) : K (y,t)-D (y,t)=(c30rTod5AngularLabelDivergence a (angularTestSlice p t) y-
        c30rTod5AngularLabelDrift b (angularTestSlice p t) y)*u y := by
      have a : chartDivergenceScalar a₀ p (y,t)=c30rTod5AngularLabelDivergence a (angularTestSlice p t) y := by
        rw [lifted_angular_block_has_the_original_two_slot_operator _ A _ P.1 _ _ 0]
        simp only [zero_mul,sameCubeDirectionalConstantZero,add_zero]
      change chartDivergenceScalar a₀ p (y,t)*u y-D (y,t)=_
      have H : D (y,t)=c30rTod5AngularLabelDrift b (angularTestSlice p t) y*u y :=
        lifted_angular_drift_keeps_its_true_two_test_slots b u p P.1 y t
      rw [a,H]
      ring
    have intHoriz : (∫ y,K y-D y ∂cubeLebesgue)=0 := by
      change (∫ y,K y-D y ∂μ.prod ν)=0
      have H : Integrable (fun y=>K y-D y) (μ.prod ν) := Kint.sub Dint
      rw [integral_prod_symm _ H]
      have Z (t : ℝ) : ∫ y,K (y,t)-D (y,t) ∂μ=0 := by
        obtain ⟨Pc,Kc,Tc⟩ := liftedRoom_slice_smooth_support U (⟨I,isOpen_Ioo⟩ : Opens ℝ) p P t
        simpa only [eK] using weak _ Pc Kc Tc
      simp only [Z,integral_zero]
    have intVert : (∫ y,X y ∂cubeLebesgue)=0 := by
      change (∫ y,X y ∂μ.prod ν)=0
      rw [integral_prod (μ:=μ) (ν:=ν) X (show Integrable X (μ.prod ν) from Xint)]
      have E (y : P₂) : ∫ t,X (y,t) ∂ν=0 := by
        change (∫ t,chartDirectional (cubeCoordinate (Fin.last 2))
          (chartDirectional (cubeCoordinate (Fin.last 2)) p) (y,t)*u y)=0
        rw [integral_mul_const,added_unit_direction_has_no_distributional_charge U p P y,zero_mul]
      simp only [E,integral_zero]
    have eq (y : CubePoint) : chartDivergenceScalar a₁ p y*v y=K y+X y := by
      rcases y with ⟨z,t⟩
      have V₀ := lifted_angular_block_has_the_original_two_slot_operator a A p P.1 z t 0
      have V₁ := lifted_angular_block_has_the_original_two_slot_operator a A p P.1 z t 1
      simp only [zero_mul,one_mul,sameCubeDirectionalConstantZero,add_zero] at V₀ V₁
      change chartDivergenceScalar a₁ p (z,t)*u z=
        chartDivergenceScalar a₀ p (z,t)*u z+_
      rw [V₀,V₁]
      exact add_mul _ _ _
    simp_rw [eq]
    rw [integral_add Kint Xint,intVert,add_zero]
    rw [integral_sub Kint Dint] at intHoriz
    exact sub_eq_zero.mp intHoriz
  have mid : (x,(1/2:ℝ))∈Ω := ⟨xU,by norm_num [I,mem_Ioo]⟩
  obtain ⟨W,midW,WΩ,q,smooth,matchW⟩ := actualNHLabel_native_drift_stationary_scalar_same_L2_smooth
    Ω (x,1/2) mid a₁ As₁ sym₁ c cp ell₁ v b₁ Bs v2 vw
  obtain ⟨V,J,Vo,Jo,xV,tJ,VJ⟩ := isOpen_prod_iff.mp W.isOpen x (1/2:ℝ) midW
  have VU : V⊆U := by
    intro z Z
    have Q : (z,(1/2:ℝ))∈Ω := WΩ (VJ (show (z,(1/2:ℝ))∈V×ˢJ from ⟨Z,tJ⟩))
    exact Q.1
  have α : q=ᵐ[(μ.restrict V).prod (ν.restrict J)] v := by
    rw [Measure.prod_restrict]
    exact matchW.filter_mono (ae_mono (Measure.restrict_mono VJ le_rfl))
  have σ : MeasurePreserving (Prod.swap : ℝ×P₂→CubePoint) ((ν.restrict J).prod (μ.restrict V)) ((μ.restrict V).prod (ν.restrict J)) :=
    Measure.measurePreserving_swap
  have swapped : (fun z : ℝ×P₂=>q z.swap)=ᵐ[(ν.restrict J).prod (μ.restrict V)] (fun z=>v z.swap) :=
    α.comp_tendsto σ.quasiMeasurePreserving.tendsto_ae
  have aeS : ∀ᵐ t ∂(ν.restrict J),∀ᵐ y ∂(μ.restrict V),q (y,t)=u y :=
    Measure.ae_ae_eq_curry_of_prod swapped
  have Jp : ν J≠0 := (Jo.measure_pos _ ⟨1/2,tJ⟩).ne'
  haveI : NeBot (ae (ν.restrict J)) := by
    constructor
    intro h
    have E : ∀ᵐ _ : ℝ ∂(ν.restrict J),False := by rw [h];simp
    have Z : (ν.restrict J) univ=0 := by simpa using ae_iff.mp E
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at Z
    exact Jp Z
  obtain ⟨t,T,Ft⟩ := ((ae_restrict_mem Jo.measurableSet).and aeS).exists
  let r := fun y : P₂=>q (y,t)
  have Rs : ContDiffOn ℝ ∞ r V := smooth.comp
    ((contDiff_id.prodMk contDiff_const).contDiffOn) (fun y Y=>VJ ⟨Y,T⟩)
  exact ⟨⟨V,Vo⟩,xV,VU,r,Rs,Ft⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_two_dimensional_angular_weak_density_has_its_own_smooth_local_representative