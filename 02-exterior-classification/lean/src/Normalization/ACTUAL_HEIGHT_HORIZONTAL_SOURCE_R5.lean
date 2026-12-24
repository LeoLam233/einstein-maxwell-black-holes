import TOD2_NORM_TRUE_HEIGHT_PHYSICAL_RADIUS_PRICES_R3
import Mathlib.Tactic.FinCases

/-! Differentiate the same physical radial field horizontally
in its endpoint x, while fixing height. On the interior of the
proved physical strip no derivative of the auxiliary saturation
is charged. The two true terms are q_j and s*x^a∂_j q_a. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4380
set_option maxHeartbeats 2700000
local notation "E" => SpaceModel
local notation "X" => NormPlane

def normTruePlanarEndpointAxis (j : Fin 2) : X := ![(1,0),(0,1)] j

theorem norm_actual_horizontal_source_reads_original_q
    (q : E→Fin 2→ℝ) (Z s y : ℝ) (x : X) (j : Fin 2)
    (_R0 : 0<normTransverseRadius Z (s • x))
    (small : |y|<normTransverseRadius Z (s • x)/4)
    (regular : DifferentiableAt ℝ (normOriginalSaturatedHeightActual q Z) (s,(x,y)))
    (qreg : ∀i:Fin 2,DifferentiableAt ℝ (fun p=>q p i)
      (normOriginalPlanarPhysicalPoint (s • x) (Z+y))) :
    let p := normOriginalPlanarPhysicalPoint (s • x) (Z+y)
    fderiv ℝ (normOriginalSaturatedHeightActual q Z) (s,(x,y))
      (0,(normTruePlanarEndpointAxis j,0))=
      -(q p j+s*(x.1*fderiv ℝ (fun w=>q w 0) p (endUnitAxis j.castSucc)+
                 x.2*fderiv ℝ (fun w=>q w 1) p (endUnitAxis j.castSucc))) := by
  intro p
  let u := normTruePlanarEndpointAxis j
  let X₀ := fun t:ℝ=>x+t • u
  let P := fun t:ℝ=>normOriginalPlanarPhysicalPoint (s • X₀ t) (Z+y)
  let T := fun t:ℝ=>(s,(X₀ t,y))
  have z : X₀ 0=x := by simp [X₀]
  let Xcl : ℝ→L[ℝ]X := ContinuousLinearMap.toSpanSingleton ℝ u
  have xp : HasDerivAt X₀ u 0 := by
    have r : HasFDerivAt X₀ Xcl 0 := Xcl.hasFDerivAt.const_add x
    simpa [Xcl] using r.hasDerivAt
  have xp₁ : HasDerivAt (fun t:ℝ=>(X₀ t).1) u.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 xp
  have xp₂ : HasDerivAt (fun t:ℝ=>(X₀ t).2) u.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 xp
  have tp : HasDerivAt T (0,(u,0)) 0 :=
    (hasDerivAt_const (0:ℝ) s).prodMk (xp.prodMk (hasDerivAt_const (0:ℝ) y))
  have tz : T 0=(s,(x,y)) := by simp [T,z]
  have pz : P 0=p := by simp [P,z,p]
  have pa : HasDerivAt P (s • endUnitAxis j.castSucc) 0 := by
    have a := (xp₁.const_mul s).smul_const (endUnitAxis (0:Ix3))
    have b := (xp₂.const_mul s).smul_const (endUnitAxis (1:Ix3))
    have H := (a.add b).add_const ((Z+y) • endUnitAxis (2:Ix3))
    fin_cases j <;> simpa [P,normOriginalPlanarPhysicalPoint,u,normTruePlanarEndpointAxis,_root_.add_apply] using H
  have yNear : ∀ᶠ t:ℝ in 𝓝 0,|y|<normTransverseRadius Z (s • X₀ t)/4 := by
    have r : Continuous (fun t=>normTransverseRadius Z (s • X₀ t)/4) := by
      unfold X₀ normTransverseRadius
      fun_prop
    apply (continuousAt_const.eventually_lt r.continuousAt)
    simpa only [z] using small
  have near : (normOriginalSaturatedHeightActual q Z ∘ T)=ᶠ[𝓝 (0:ℝ)]
      (fun t=> -((X₀ t).1*q (P t) 0+(X₀ t).2*q (P t) 1)) := by
    filter_upwards [yNear] with t ht
    change -((X₀ t).1*q (normOriginalHeightPhasePoint Z (s,(X₀ t,y))) 0+
      (X₀ t).2*q (normOriginalHeightPhasePoint Z (s,(X₀ t,y))) 1)=_
    unfold normOriginalHeightPhasePoint
    dsimp only
    have R : 0<normTransverseRadius Z (s • X₀ t) := by linarith only [ht,abs_nonneg y]
    rw [norm_smooth_scaledHeight_unchanged_when_physical _ _ R ht.le]
  have xy (i:Fin 2) : HasDerivAt (fun t:ℝ=>q (P t) i)
      (s*fderiv ℝ (fun w=>q w i) p (endUnitAxis j.castSucc)) 0 := by
    have G : DifferentiableAt ℝ (fun p=>q p i) (P 0) := pz.symm ▸ qreg i
    change HasDerivAt ((fun w=>q w i) ∘ P) (s*fderiv ℝ (fun w=>q w i) p (endUnitAxis j.castSucc)) 0
    simpa only [pz,map_smul,smul_eq_mul] using G.hasFDerivAt.comp_hasDerivAt 0 pa
  have out : HasDerivAt (normOriginalSaturatedHeightActual q Z ∘ T)
      (fderiv ℝ (normOriginalSaturatedHeightActual q Z) (s,(x,y)) (0,(u,0))) 0 := by
    have g : DifferentiableAt ℝ (normOriginalSaturatedHeightActual q Z) (T 0) := tz.symm ▸ regular
    simpa only [tz] using g.hasFDerivAt.comp_hasDerivAt 0 tp
  have h := (((xp₁.mul (xy 0)).add (xp₂.mul (xy 1))).neg).congr_of_eventuallyEq near
  have endpoint := out.unique h
  rw [z,pz] at endpoint
  fin_cases j <;> simp [u,normTruePlanarEndpointAxis] at endpoint ⊢ <;> linarith only [endpoint]

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_actual_horizontal_source_reads_original_q
