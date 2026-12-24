import integration_tod3.RecoveryActualNormalConformalRicciFromSameFlat
import integration_tod3.StationaryActualTimeChartBasis

/-! C30R's static chart is the same spatial metric h with
a real time-first block −L, L=N². No conformal flatness or
field equations are presumed in this Christoffel calculation. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13600000

def actualRecoveryProductSpace : SpaceTimeModel→L[ℝ]SpaceModel :=
  (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp ChartCovariance.actualAxisRepack.toContinuousLinearMap

theorem actual_recovery_product_spatial_axes (i : Ix3) :
    actualRecoveryProductSpace (eAxis 0)=0 ∧
    actualRecoveryProductSpace (eAxis i.succ)=endUnitAxis i := by
  constructor
  · change (ChartCovariance.actualAxisRepack (eAxis 0)).2=0
    rw [ChartCovariance.actual_axisRepack_axis0]
  · apply PiLp.ext
    intro j
    change (if j.succ=i.succ then (1:ℝ) else 0)=(if i=j then (1:ℝ) else 0)
    by_cases h : i=j <;> simp [h,eq_comm]

theorem actual_recovery_product_scalar_written_partial
    (u : SpaceModel→ℝ) (x : SpaceTimeModel)
    (ud : DifferentiableAt ℝ u (actualRecoveryProductSpace x)) (i : Ix3) :
    chartPartial (u∘actualRecoveryProductSpace) x 0=0 ∧
    chartPartial (u∘actualRecoveryProductSpace) x i.succ=
      normCutSpatialPartial u (actualRecoveryProductSpace x) i := by
  have d := (ud.hasFDerivAt.comp x actualRecoveryProductSpace.hasFDerivAt).fderiv
  unfold chartPartial normCutSpatialPartial
  rw [d]
  change fderiv ℝ u (actualRecoveryProductSpace x) (actualRecoveryProductSpace (eAxis 0))=0 ∧
    fderiv ℝ u (actualRecoveryProductSpace x) (actualRecoveryProductSpace (eAxis i.succ))=
      fderiv ℝ u (actualRecoveryProductSpace x) (endUnitAxis i)
  rw [(actual_recovery_product_spatial_axes i).1,(actual_recovery_product_spatial_axes i).2,map_zero]
  exact ⟨rfl,rfl⟩

def actualRecoveryStaticBlock (L : ℝ) (h : SpinRealMatrix) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>Fin.cases (Fin.cases (-L) (fun _=>0) j)
    (fun i=>Fin.cases 0 (fun j=>h i j) j) i

def actualRecoveryStaticWritten (L : SpaceModel→ℝ) (h : SpatialCov2) : Cov2 :=
  fun x=>actualRecoveryStaticBlock (L (actualRecoveryProductSpace x)) (h (actualRecoveryProductSpace x))

theorem actual_recovery_static_block_inverse (L : ℝ) (h : SpinRealMatrix)
    (L0 : L≠0) (U : IsUnit h.det) :
    (actualRecoveryStaticBlock L h)⁻¹=actualRecoveryStaticBlock L⁻¹ h⁻¹ := by
  let G := actualRecoveryStaticBlock L h
  let J := actualRecoveryStaticBlock L⁻¹ h⁻¹
  have iG : G*J=1 := by
    ext i j
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · simp [G,J,actualRecoveryStaticBlock,Matrix.mul_apply,Fin.sum_univ_succ,L0]
    · simp [G,J,actualRecoveryStaticBlock,Matrix.mul_apply,Fin.sum_univ_succ,
        Ne.symm (Fin.succ_ne_zero j)]
    · simp [G,J,actualRecoveryStaticBlock,Matrix.mul_apply,Fin.sum_univ_succ]
    · have E := congrFun (congrFun (Matrix.mul_nonsing_inv h U) i) j
      simpa [G,J,actualRecoveryStaticBlock,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] using E
  have U' : IsUnit G.det := by
    have D := congrArg Matrix.det iG
    rw [Matrix.det_mul,Matrix.det_one] at D
    exact ⟨⟨G.det,J.det,D,(mul_comm _ _).trans D⟩,rfl⟩
  change G⁻¹=J
  calc
    G⁻¹=G⁻¹*(G*J) := by rw [iG,mul_one]
    _=J := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ U',one_mul]

def actualRecoveryStaticGammaWord (L : SpaceModel→ℝ) (h : SpatialCov2)
    (x : SpaceModel) (a i j : Ix4) : ℝ :=
  let q := actualRecoveryLogDifferentialAxis L x
  let d := fun k=>q k/(2*L x)
  Fin.cases
    (Fin.cases (Fin.cases 0 d j) (fun i=>Fin.cases (d i) (fun _=>0) j) i)
    (fun a=>Fin.cases
      (Fin.cases ((((h x)⁻¹).mulVec q) a/2) (fun _=>0) j)
      (fun i=>Fin.cases 0 (fun j=>actualNativeSpinGamma h i x a j) j) i) a

theorem actual_recovery_static_true_Christoffels
    (L : SpaceModel→ℝ) (h : SpatialCov2) (z : SpaceTimeModel)
    (Lp : L (actualRecoveryProductSpace z)≠0) (U : IsUnit (h (actualRecoveryProductSpace z)).det)
    (ld : DifferentiableAt ℝ L (actualRecoveryProductSpace z))
    (hd : ∀ i j,DifferentiableAt ℝ (fun y=>h y i j) (actualRecoveryProductSpace z))
    (hs : ∀ᶠ y in 𝓝 (actualRecoveryProductSpace z),∀ i j,h y i j=h y j i)
    (a i j : Ix4) :
    christoffel (actualRecoveryStaticWritten L h) z a i j=
      actualRecoveryStaticGammaWord L h (actualRecoveryProductSpace z) a i j := by
  let x := actualRecoveryProductSpace z
  let G := actualRecoveryStaticWritten L h
  have inv : (G z)⁻¹=actualRecoveryStaticBlock (L x)⁻¹ (h x)⁻¹ :=
    actual_recovery_static_block_inverse (L x) (h x) Lp U
  have at0 (a b : Ix4) : chartPartial (fun y=>G y a b) z 0=0 := by
    refine Fin.cases ?_ (fun a=>?_) a <;> refine Fin.cases ?_ (fun b=>?_) b
    · exact (actual_recovery_product_scalar_written_partial (fun y=> -L y) z ld.neg 0).1
    · exact (actual_recovery_product_scalar_written_partial (fun _=>0) z (differentiableAt_const 0) 0).1
    · exact (actual_recovery_product_scalar_written_partial (fun _=>0) z (differentiableAt_const 0) 0).1
    · exact (actual_recovery_product_scalar_written_partial (fun y=>h y a b) z (hd a b) 0).1
  have as0 (k : Ix3) : chartPartial (fun y=>G y 0 0) z k.succ= -actualRecoveryLogDifferentialAxis L x k := by
    have E := (actual_recovery_product_scalar_written_partial (fun y=> -L y) z ld.neg k).2
    change chartPartial (fun y=>G y 0 0) z k.succ=normCutSpatialPartial (fun y=> -L y) x k at E
    rw [E]
    have J := ld.hasFDerivAt.neg.fderiv
    change fderiv ℝ (fun y=> -L y) x= -(fderiv ℝ L x) at J
    change fderiv ℝ (fun y=> -L y) x (endUnitAxis k)= -(fderiv ℝ L x (endUnitAxis k))
    rw [J]
    rfl
  have az0 (k l : Ix3) : chartPartial (fun y=>G y 0 l.succ) z k.succ=0 := by
    change (fderiv ℝ (fun _ : SpaceTimeModel=>(0:ℝ)) z) (eAxis k.succ)=0
    simp
  have a0z (k l : Ix3) : chartPartial (fun y=>G y l.succ 0) z k.succ=0 := by
    change (fderiv ℝ (fun _ : SpaceTimeModel=>(0:ℝ)) z) (eAxis k.succ)=0
    simp
  have azz (k i j : Ix3) : chartPartial (fun y=>G y i.succ j.succ) z k.succ=
      normCutSpatialPartial (fun y=>h y i j) x k :=
    (actual_recovery_product_scalar_written_partial (fun y=>h y i j) z (hd i j) k).2
  change christoffel G z a i j=_
  unfold christoffel
  rw [inv,Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a=>?_) a <;> refine Fin.cases ?_ (fun i=>?_) i <;>
    refine Fin.cases ?_ (fun j=>?_) j
  all_goals simp only [actualRecoveryStaticBlock,actualRecoveryStaticGammaWord,Fin.cases_zero,
    Fin.cases_succ,at0,as0,az0,a0z,azz,add_zero,zero_add,sub_zero,
    zero_sub,neg_neg,zero_mul,mul_zero,Finset.sum_const_zero,zero_div]
  · field_simp [x,Lp]
    ring
  · field_simp [x,Lp]
    ring
  · rfl
  · change _=normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) a
    rw [norm_original_true_spatial_Christoffel_axes,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    have rev (a b d : Ix3) :
        normCutSpatialPartial (fun y=>h y a b) x d=normCutSpatialPartial (fun y=>h y b a) x d := by
      have E : (fun y=>h y a b)=ᶠ[𝓝 x](fun y=>h y b a) := hs.mono fun y Y=>Y a b
      exact congrArg (fun q : SpaceModel→L[ℝ]ℝ=>q (endUnitAxis d)) E.fderiv_eq
    rw [rev k j i,rev k i j]

#print axioms actual_recovery_product_spatial_axes
#print axioms actual_recovery_product_scalar_written_partial
#print axioms actual_recovery_static_block_inverse
#print axioms actual_recovery_static_true_Christoffels
end
end EMClassification.Tod3.Recovery