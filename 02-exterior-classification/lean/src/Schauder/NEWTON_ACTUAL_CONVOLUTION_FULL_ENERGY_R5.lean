import TOD4_SCHAUDER_NEWTON_ACTUAL_ENERGY_TRANSFER_R2

/-! Actual radial cutoff Hessians of N*u have a common r^{-3}
tail, with the same compact smooth source in the potential and in
the diagonal Laplacian trace. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_fixed_cut_two_jets_bounded :
    ∃ C≥0,∀ x, (∀ i : Ix3,|graphDir (endUnitAxis i) actualNewtonEnergyCut x|≤C) ∧
      ∀ i j : Ix3,|graphCoreHessian actualNewtonEnergyCut x i j|≤C := by
  have s := actualNewton_energy_fixed_cut.1
  have c := actualNewton_energy_fixed_cut.2.1
  have U (i : Ix3) := actualGraph_compact_smooth_real_bound (graphDir (endUnitAxis i) actualNewtonEnergyCut)
    (graphDir_smooth actualNewtonEnergyCut (endUnitAxis i) s).continuous
    (graphDir_compact actualNewtonEnergyCut (endUnitAxis i) c)
  have V (i j : Ix3) := actualGraph_compact_smooth_real_bound
    (fun x=>graphCoreHessian actualNewtonEnergyCut x i j)
    (graphCoreHessian_smooth actualNewtonEnergyCut s i j).continuous
    (graphCoreHessian_compact actualNewtonEnergyCut c i j)
  choose A hA hU using U
  choose B hB hV using V
  let C := (∑ i : Ix3,A i)+∑ i : Ix3,∑ j : Ix3,B i j
  have a₀ : 0≤∑ i : Ix3,A i := Finset.sum_nonneg (fun i _=>hA i)
  have b₀ : 0≤∑ i : Ix3,∑ j : Ix3,B i j := Finset.sum_nonneg
    (fun i _=>Finset.sum_nonneg (fun j _=>hB i j))
  refine ⟨C,add_nonneg a₀ b₀,fun x=>⟨?_,?_⟩⟩
  · intro i
    exact (hU i x).trans ((Finset.single_le_sum (fun j _=>hA j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right b₀))
  · intro i j
    have L : B i j≤∑ k : Ix3,B i k :=
      Finset.single_le_sum (fun k _=>hB i k) (Finset.mem_univ j)
    have J : (∑ k : Ix3,B i k)≤∑ i : Ix3,∑ k : Ix3,B i k :=
      Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun q _=>hB k q)) (Finset.mem_univ i)
    exact (hV i j x).trans (L.trans (J.trans (le_add_of_nonneg_left a₀)))

theorem actualNewton_convolution_cutoff_common_tail
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hU : HasCompactSupport u)
    (S : ℝ) (hS : 0<S) (hSupp : tsupport u⊆closedBall (0:SpaceModel) S) :
    ∃ B≥0,∀ r>0,∀ x,2*S<‖x‖→∀ i j : Ix3,
      |graphCoreHessian (fun y=>actualNewtonEnergyScaledCut r y*graphNewtonConvolution u y) x i j|≤
        B*(‖x‖^3)⁻¹ := by
  obtain ⟨K,hK,hCut⟩ := actualNewton_fixed_cut_two_jets_bounded
  let v := graphNewtonConvolution u
  let C := graphNewtonScale*(∫ y,|u y|)
  have hκ : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have hC : 0≤C := mul_nonneg hκ (integral_nonneg (fun _=>abs_nonneg _))
  have hv : ContDiff ℝ ∞ v := actualNewton_convolution_smooth u hU hu
  refine ⟨(32+24*K)*C,by positivity,?_⟩
  intro r hr x hx i j
  let χ := actualNewtonEnergyScaledCut r
  let d := ‖x‖
  let p := d⁻¹
  have hd : 0<d := (by positivity : 0<2*S).trans hx
  have hp : 0<p := inv_pos.mpr hd
  have χS : ContDiff ℝ ∞ χ := (actualNewton_energy_scaled_cut_smooth_and_compact hr).1
  have eq := actualNewton_energy_real_product_Hessian χ v χS hv x i j
  change |graphCoreHessian (fun y=>χ y*v y) x i j|≤_
  rw [eq]
  by_cases hxR : 2*r<d
  · have E := (actualNewton_energy_cut_germ_zero r hr x hxR).eq_of_nhds
    obtain ⟨eI,eII⟩ := actualNewton_energy_cut_local_const_derivatives r hr x (Or.inr hxR) i j
    have eJ := (actualNewton_energy_cut_local_const_derivatives r hr x (Or.inr hxR) j i).1
    have e₀ : χ x=0 := E
    change graphDir (endUnitAxis i) χ x=0 at eI
    change graphDir (endUnitAxis j) χ x=0 at eJ
    change graphCoreHessian χ x i j=0 at eII
    rw [e₀,eI,eJ,eII]
    simp
    positivity
  have hR : (d/2)≤r := by linarith only [le_of_not_gt hxR]
  have invR : r⁻¹≤2*p := by
    refine ((inv_le_inv₀ hr (by positivity)).2 hR).trans_eq ?_
    dsimp only [p]
    field_simp
  have hOne : |χ x|≤1 := by
    have q := actualNewton_energy_fixed_cut.2.2.2.1 (r⁻¹ • x)
    change |actualNewtonEnergyCut (r⁻¹ • x)|≤1
    rw [abs_of_nonneg q.1]
    exact q.2
  have dχ (k : Ix3) : |graphDir (endUnitAxis k) χ x|≤2*K*p := by
    rw [(actualNewton_energy_scaled_cut_derivatives r x k k).1,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hr.le)]
    have H := (hCut (r⁻¹ • x)).1 k
    exact (mul_le_mul invR H (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ddχ : |graphCoreHessian χ x i j|≤4*K*p^2 := by
    rw [(actualNewton_energy_scaled_cut_derivatives r x i j).2,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have H := (hCut (r⁻¹ • x)).2 i j
    exact (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) invR _) H
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have tail := actualNewton_convolution_same_far_two_jets u hu hU x S hS hx hSupp
  have E' : (d/2)⁻¹=2*p := by dsimp only [p]; field_simp
  have t₀ : |v x|≤2*C*p := by
    apply tail.1.trans_eq
    change graphNewtonScale*(d/2)⁻¹*(∫ y,|u y|)=_
    rw [E']
    unfold C
    ring
  have t₁ (k : Ix3) : |graphDir (endUnitAxis k) v x|≤4*C*p^2 := by
    apply (tail.2.1 k).trans_eq
    change graphNewtonScale*((d/2)^2)⁻¹*(∫ y,|u y|)=_
    rw [←inv_pow,E']
    unfold C
    ring
  have t₂ : |graphCoreHessian v x i j|≤32*C*p^3 := by
    apply (tail.2.2 i j).trans_eq
    change 4*graphNewtonScale*((d/2)^3)⁻¹*(∫ y,|u y|)=_
    rw [←inv_pow,E']
    unfold C
    ring
  have p₀ : |χ x*graphCoreHessian v x i j|≤32*C*p^3 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hOne t₂ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have p₁ : |v x*graphCoreHessian χ x i j|≤8*K*C*p^3 := by
    rw [abs_mul]
    exact (mul_le_mul t₀ ddχ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have p₂ : |graphDir (endUnitAxis i) χ x*graphDir (endUnitAxis j) v x|≤8*K*C*p^3 := by
    rw [abs_mul]
    exact (mul_le_mul (dχ i) (t₁ j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have p₃ : |graphDir (endUnitAxis i) v x*graphDir (endUnitAxis j) χ x|≤8*K*C*p^3 := by
    rw [abs_mul]
    exact (mul_le_mul (t₁ i) (dχ j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let q₀ := χ x*graphCoreHessian v x i j
  let q₁ := v x*graphCoreHessian χ x i j
  let q₂ := graphDir (endUnitAxis i) χ x*graphDir (endUnitAxis j) v x
  let q₃ := graphDir (endUnitAxis i) v x*graphDir (endUnitAxis j) χ x
  change |q₀+q₁+q₂+q₃|≤_
  have T := (abs_add_le (q₀+q₁+q₂) q₃).trans
    (add_le_add (abs_add_le (q₀+q₁) q₂) (le_rfl (a:=|q₃|)))
  have U := add_le_add (add_le_add ((abs_add_le q₀ q₁).trans (add_le_add p₀ p₁)) p₂) p₃
  exact T.trans (U.trans_eq (by
    change _=(32+24*K)*C*(d^3)⁻¹
    rw [←inv_pow]
    change _=(32+24*K)*C*p^3
    ring))
theorem actualNewton_original_convolution_Hessian_L2_identity
    (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) (hU : HasCompactSupport u)
    (S : ℝ) (hS : 0<S) (hSupp : tsupport u⊆closedBall (0:SpaceModel) S) :
    (∫ x,∑ i : Ix3,∑ j : Ix3,(graphCoreHessian (graphNewtonConvolution u) x i j)^2)=
      ∫ x,(u x)^2 := by
  obtain ⟨B,hB,HB⟩ := actualNewton_convolution_cutoff_common_tail u hu hU S hS hSupp
  have H := actualNewton_cutoff_Hessian_energy_identity (graphNewtonConvolution u)
    (actualNewton_convolution_smooth u hU hu) (2*S) B (by positivity) hB
    (fun r hr x hx i j=>HB r (by linarith only [hr,hS]) x hx i j)
  have G (x : SpaceModel) : graphCoreLaplacian (graphNewtonConvolution u) x=u x :=
    actualNewton_convolution_solves_laplace u hu hU x
  simpa only [G] using H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_fixed_cut_two_jets_bounded
#print axioms EMClassification.Tod4.actualNewton_convolution_cutoff_common_tail
#print axioms EMClassification.Tod4.actualNewton_original_convolution_Hessian_L2_identity
