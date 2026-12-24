import TOD2_NORM_ACTUAL_HEIGHT_HORIZONTAL_SOURCE_R5

/-! Weight the two exactly differentiated endpoint terms
on the true unclipped radial history, uniformly in x and s. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4430
set_option maxHeartbeats 2900000
local notation "E" => SpaceModel
local notation "X" => NormPlane

theorem norm_actual_horizontal_source_the_original_radial_weight
    (q : E→Fin 2→ℝ) (Z s y : ℝ) (x : X) (j : Fin 2) (hZ : 0<Z)
    (C δ : ℝ) (C0 : 0≤C) (δ0 : 0<δ)
    (small : |y|<normTransverseRadius Z (s • x)/4)
    (regular : DifferentiableAt ℝ (normOriginalSaturatedHeightActual q Z) (s,(x,y)))
    (price : let p := normOriginalPlanarPhysicalPoint (s • x) (Z+y)
      ∀i:Fin 2,NormWeightedCartesianJet (fun w=>q w i) 0 p
        (C*‖p‖^(-δ:ℝ)) (C*‖p‖^(-1-δ:ℝ)) (C*‖p‖^(-2-δ:ℝ))) :
    |fderiv ℝ (normOriginalSaturatedHeightActual q Z) (s,(x,y))
      (0,(normTruePlanarEndpointAxis j,0))|≤
     C*((2:ℝ)^δ+2*2^(1+δ:ℝ))*(normTransverseRadius Z (s • x))^(-δ:ℝ) := by
  let R := normTransverseRadius Z (s • x)
  let p := normOriginalPlanarPhysicalPoint (s • x) (Z+y)
  have R0 : 0<R := norm_transverse_radius_positive Z hZ _
  have cap : |y|≤R/2 := small.le.trans (by linarith only [R0])
  have r : R/2≤‖p‖ := by
    unfold p
    rw [norm_original_planarPhysicalPoint_radius]
    exact (norm_original_transverse_physical_radial_strip Z x s y cap).1
  have D := norm_actual_horizontal_source_reads_original_q q Z s y x j R0 small regular
    (fun i=>(price i).reg.differentiableAt (by decide))
  rw [D,abs_neg]
  have Q := norm_physical_height_power_transfer R ‖p‖ δ R0 r δ0.le
  have W := norm_physical_height_power_transfer R ‖p‖ (1+δ) R0 r (by linarith only [δ0])
  have q₀ : |q p j|≤C*2^δ*R^(-δ:ℝ) := by
    have k : |q p j|≤C*‖p‖^(-δ:ℝ) := by simpa only [sub_zero] using (price j).value
    exact (k.trans (mul_le_mul_of_nonneg_left Q C0)).trans_eq (by ring)
  have f (i:Fin 2) :
      |fderiv ℝ (fun w=>q w i) p (endUnitAxis j.castSucc)|≤C*2^(1+δ:ℝ)*R^(-1-δ:ℝ) := by
    have dw : |fderiv ℝ (fun w=>q w i) p (endUnitAxis j.castSucc)|≤C*‖p‖^(-(1+δ):ℝ) := by
      simpa only [normActualOrdinaryPartial,show -(1+δ)= -1-δ by ring] using (price i).first j.castSucc
    refine (dw.trans (mul_le_mul_of_nonneg_left W C0)).trans_eq ?_
    rw [show -(1+δ)= -1-δ by ring,←mul_assoc]
  have hR : R^2=Z^2+(s*x.1)^2+(s*x.2)^2 := by
    unfold R normTransverseRadius
    exact Real.sq_sqrt (by positivity)
  have sx₁ : |s*x.1|≤R := by
    rw [←Real.sqrt_sq_eq_abs,←Real.sqrt_sq R0.le]
    apply Real.sqrt_le_sqrt
    nlinarith only [hR,sq_nonneg Z,sq_nonneg (s*x.2)]
  have sx₂ : |s*x.2|≤R := by
    rw [←Real.sqrt_sq_eq_abs,←Real.sqrt_sq R0.le]
    apply Real.sqrt_le_sqrt
    nlinarith only [hR,sq_nonneg Z,sq_nonneg (s*x.1)]
  let d₀ := fderiv ℝ (fun w=>q w 0) p (endUnitAxis j.castSucc)
  let d₁ := fderiv ℝ (fun w=>q w 1) p (endUnitAxis j.castSucc)
  have ht (s0 d0:ℝ) (hs:|s0|≤R) (hd:|d0|≤C*2^(1+δ:ℝ)*R^(-1-δ:ℝ)) :
      |s0*d0|≤C*2^(1+δ:ℝ)*R^(-δ:ℝ) := by
    rw [abs_mul]
    refine (mul_le_mul hs hd (abs_nonneg _) R0.le).trans_eq ?_
    have rp : R*R^(-1-δ:ℝ)=R^(-δ:ℝ) := by
      calc
        _=R^(1:ℝ)*R^(-1-δ:ℝ) := by rw [Real.rpow_one]
        _=R^(1+(-1-δ):ℝ) := (Real.rpow_add R0 _ _).symm
        _=_ := by congr 1;ring
    calc
      _=(C*2^(1+δ:ℝ))*(R*R^(-1-δ:ℝ)) := by ring
      _=_ := by rw [rp]
  change |q p j+s*(x.1*d₀+x.2*d₁)|≤_
  have rest : s*(x.1*d₀+x.2*d₁)=(s*x.1)*d₀+(s*x.2)*d₁ := by ring
  rw [rest]
  have one := abs_add_le (q p j) ((s*x.1)*d₀+(s*x.2)*d₁)
  have two := abs_add_le ((s*x.1)*d₀) ((s*x.2)*d₁)
  have a := ht (s*x.1) d₀ sx₁ (f 0)
  have b := ht (s*x.2) d₁ sx₂ (f 1)
  nlinarith only [one,two,q₀,a,b]

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_actual_horizontal_source_the_original_radial_weight
