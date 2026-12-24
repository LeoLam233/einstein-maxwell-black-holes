import TOD4_DEGENERATE_END_ACTUAL_NH_RADIAL_BARRIER_PRESSURE_R2
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the genuine near-horizon coordinates the observer conormal for the
radial barrier t=b(x) is the actual metric dual dt−b' dx. The derivative
of the same stationary angular reindexing subtracts Y times the original
time column. No new density or angular component is selected. -/
theorem c30rTod5_the_same_degenerate_barrier_has_the_actual_radial_and_both_stationary_angular_density_currents
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (Γ x d b : ℝ) (G : 0<Γ) (X : 0<x) (W Y : E)
    (H : 0<1-x^4*b^2) :
    let a := actualNHDegenerateTimeDual Γ x W-b • (actualNHDegenerateRadialDual Γ x : actualNHSpacetimePhase E)
    let P := -actualNHDegenerateStaticTimeModel γ Γ x W a a
    let c := d*Real.sqrt Γ/Real.sqrt (1-x^4*b^2)
    (Γ*d)*(-a.2.1/Real.sqrt P)=d*Real.sqrt Γ*x^3*b/Real.sqrt (1-x^4*b^2) ∧
      (-(Γ*d)/Real.sqrt P) • (a.2.2-a.1 • Y)=(-c) • W+(-(c/x)) • Y := by
  intro a P c
  let r := Real.sqrt (1-x^4*b^2)
  let s := Real.sqrt Γ
  have s₀ : 0<s := Real.sqrt_pos.2 G
  have r₀ : 0<r := Real.sqrt_pos.2 H
  obtain ⟨Pread,rad⟩ := actualNH_same_radial_barrier_conormal_pressure_and_density_flux
    γ Γ x d b G X W H
  change P=(1-x^4*b^2)/(Γ*x^2) at Pread
  have S : Real.sqrt P=r/(s*x) := by
    rw [Pread,Real.sqrt_div H.le,Real.sqrt_mul G.le,Real.sqrt_sq X.le]
  have jt : a.1=(-1)/(Γ*x^2) := by
    change (-1)/(Γ*x^2)-b*0=_
    ring
  have jy : a.2.2=(x/(Γ*x^2)) • W := by
    change (x/(Γ*x^2)) • W-b • (0:E)=_
    rw [smul_zero,sub_zero]
  refine ⟨rad,?_⟩
  rw [S,jt,jy,smul_sub,smul_smul,smul_smul]
  have aW : (-(Γ*d)/(r/(s*x)))*(x/(Γ*x^2))= -c := by
    change (-(Γ*d)/(r/(s*x)))*(x/(Γ*x^2))= -(d*s/r)
    field_simp [G.ne',X.ne',s₀.ne',r₀.ne'] <;> ring
  have aY : (-(Γ*d)/(r/(s*x)))*((-1)/(Γ*x^2))=c/x := by
    change (-(Γ*d)/(r/(s*x)))*((-1)/(Γ*x^2))=(d*s/r)/x
    field_simp [G.ne',X.ne',s₀.ne',r₀.ne'] <;> ring
  simp only [aW,aY,sub_eq_add_neg,neg_smul]

local notation "Ang" => ℝ×ℝ

def c30rTod5ActualPlaneVectorDivergence (w : Ang→Ang) (y : Ang) : ℝ :=
  (fderiv ℝ w y (1,0)).1+(fderiv ℝ w y (0,1)).2

private theorem samePhysicalAngularDensityProductRule
    (c : Ang→ℝ) (v : Ang→Ang) (y : Ang)
    (C : DifferentiableAt ℝ c y) (D : DifferentiableAt ℝ v y) :
    c30rTod5ActualPlaneVectorDivergence (fun z=>c z • v z) y =
      c y*c30rTod5ActualPlaneVectorDivergence v y+fderiv ℝ c y (v y) := by
  have H : HasFDerivAt (fun z=>c z • v z)
      (c y • fderiv ℝ v y+(fderiv ℝ c y).smulRight (v y)) y := C.hasFDerivAt.smul D.hasFDerivAt
  rw [c30rTod5ActualPlaneVectorDivergence,H.fderiv]
  have p (z : Ang) : z=z.1 • ((1,0):Ang)+z.2 • ((0,1):Ang) := by
    apply Prod.ext <;> simp
  unfold c30rTod5ActualPlaneVectorDivergence
  have E := congrArg (fun z:Ang=>fderiv ℝ c y z) (p (v y))
  conv_rhs at E =>
    simp only [map_add,map_smul,smul_eq_mul]
  change (c y*(fderiv ℝ v y (1,0)).1+fderiv ℝ c y (1,0)*(v y).1)+
    (c y*(fderiv ℝ v y (0,1)).2+fderiv ℝ c y (0,1)*(v y).2)=
      c y*((fderiv ℝ v y (1,0)).1+(fderiv ℝ v y (0,1)).2)+fderiv ℝ c y (v y)
  rw [E]
  ring

/-- Both angular slots of the same physical near-horizon stationary flux
are harmless for a radial barrier. Its coefficients depend on the genuine
density potential Γ and the fixed radius and slope. Each true angular
field preserves Γ and its own angular area, so no angular derivative of
the graph barrier needs to be assumed zero artificially in rotating
coordinates. -/
theorem c30rTod5_the_same_degenerate_radial_barrier_has_zero_true_angular_flux_divergence_in_both_original_fields
    (Γ d : Ang→ℝ) (W Y : Ang→Ang) (y : Ang)
    (ΓD : DifferentiableAt ℝ Γ y) (Γ₀ : 0<Γ y)
    (gW : fderiv ℝ Γ y (W y)=0) (gY : fderiv ℝ Γ y (Y y)=0)
    (WD : DifferentiableAt ℝ (fun z=>d z • W z) y)
    (YD : DifferentiableAt ℝ (fun z=>d z • Y z) y)
    (sW : c30rTod5ActualPlaneVectorDivergence (fun z=>d z • W z) y=0)
    (sY : c30rTod5ActualPlaneVectorDivergence (fun z=>d z • Y z) y=0)
    (x b : ℝ) :
    let flux := fun z=>
      (-(d z*Real.sqrt (Γ z)/Real.sqrt (1-x^4*b^2))) • W z+
        (-(d z*Real.sqrt (Γ z)/Real.sqrt (1-x^4*b^2)/x)) • Y z
    c30rTod5ActualPlaneVectorDivergence flux y=0 := by
  intro flux
  let r := Real.sqrt (1-x^4*b^2)
  let c (a : ℝ) := -(Real.sqrt a/r)
  let k (a : ℝ) := -(Real.sqrt a/r/x)
  let V := fun z=>d z • W z
  let U := fun z=>d z • Y z
  have cD : DifferentiableAt ℝ c (Γ y) := (((Real.hasDerivAt_sqrt Γ₀.ne').differentiableAt).div_const r).neg
  have kD : DifferentiableAt ℝ k (Γ y) :=
    ((((Real.hasDerivAt_sqrt Γ₀.ne').differentiableAt).div_const r).div_const x).neg
  have eq : flux=(fun z=>(c (Γ z)) • V z)+fun z=>(k (Γ z)) • U z := by
    funext z
    change _=c (Γ z) • (d z • W z)+k (Γ z) • (d z • Y z)
    rw [smul_smul,smul_smul]
    have a : c (Γ z)*d z= -(d z*Real.sqrt (Γ z)/r) := by dsimp only [c]; ring
    have b' : k (Γ z)*d z= -(d z*Real.sqrt (Γ z)/r/x) := by dsimp only [k]; ring
    rw [a,b']
  have Cv : fderiv ℝ (c∘Γ) y (V y)=0 := by
    rw [fderiv_comp y cD ΓD,ContinuousLinearMap.comp_apply]
    change fderiv ℝ c (Γ y) (fderiv ℝ Γ y (d y • W y))=0
    rw [map_smul,gW,smul_zero,map_zero]
  have Cu : fderiv ℝ (k∘Γ) y (U y)=0 := by
    rw [fderiv_comp y kD ΓD,ContinuousLinearMap.comp_apply]
    change fderiv ℝ k (Γ y) (fderiv ℝ Γ y (d y • Y y))=0
    rw [map_smul,gY,smul_zero,map_zero]
  have hV := samePhysicalAngularDensityProductRule (c∘Γ) V y (cD.comp y ΓD) WD
  have hU := samePhysicalAngularDensityProductRule (k∘Γ) U y (kD.comp y ΓD) YD
  rw [sW,Cv,mul_zero,add_zero] at hV
  rw [sY,Cu,mul_zero,add_zero] at hU
  rw [eq]
  let V' := fun z=>(c (Γ z)) • V z
  let U' := fun z=>(k (Γ z)) • U z
  have D₁ : DifferentiableAt ℝ V' y := (cD.comp y ΓD).smul WD
  have D₂ : DifferentiableAt ℝ U' y := (kD.comp y ΓD).smul YD
  have E : c30rTod5ActualPlaneVectorDivergence (V'+U') y=
      c30rTod5ActualPlaneVectorDivergence V' y+c30rTod5ActualPlaneVectorDivergence U' y := by
    unfold c30rTod5ActualPlaneVectorDivergence
    rw [fderiv_add D₁ D₂]
    change _+_=_+_
    simp only [add_apply,Prod.fst_add,Prod.snd_add]
    ring
  rw [E]
  have hv : c30rTod5ActualPlaneVectorDivergence V' y=0 := hV
  have hu : c30rTod5ActualPlaneVectorDivergence U' y=0 := hU
  rw [hv,hu,add_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_degenerate_barrier_has_the_actual_radial_and_both_stationary_angular_density_currents
#print axioms EMClassification.Tod4.c30rTod5_the_same_degenerate_radial_barrier_has_zero_true_angular_flux_divergence_in_both_original_fields
