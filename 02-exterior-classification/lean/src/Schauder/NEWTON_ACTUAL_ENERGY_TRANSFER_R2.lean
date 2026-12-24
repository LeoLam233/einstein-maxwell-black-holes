import TOD4_SCHAUDER_NEWTON_ACTUAL_ENERGY_CUTOFF_GERM_R3
import TOD4_SCHAUDER_NEWTON_ACTUAL_CONVOLUTION_FAR_PRICES_R4
import TOD4_SCHAUDER_NEWTON_ACTUAL_FAR_COMMON_REGION_R5

/-! Transfer the true compact Hessian energy by its actual radial
cuts. The only domination needed is the r⁻³ cutoff Hessian price
on the tail; squared price has the actual three-dimensional Haar
integrability. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_energy_cut_same_Hessian_interior
    (v : SpaceModel→ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0<r)
    (x : SpaceModel) (hx : ‖x‖<r) (i j : Ix3) :
    graphCoreHessian (fun y=>actualNewtonEnergyScaledCut r y*v y) x i j=graphCoreHessian v x i j := by
  let c := actualNewtonEnergyScaledCut r
  have ci : ContDiff ℝ ∞ c := (actualNewton_energy_scaled_cut_smooth_and_compact hr).1
  have c1 : c x=1 := (actualNewton_energy_cut_germ_one r hr x hx).eq_of_nhds
  have D := actualNewton_energy_cut_local_const_derivatives r hr x (Or.inl hx) i j
  have D' := actualNewton_energy_cut_local_const_derivatives r hr x (Or.inl hx) j i
  rw [actualNewton_energy_real_product_Hessian c v ci hv x i j]
  change c x*graphCoreHessian v x i j+v x*graphCoreHessian c x i j+
    graphDir (endUnitAxis i) c x*graphDir (endUnitAxis j) v x+
    graphDir (endUnitAxis i) v x*graphDir (endUnitAxis j) c x=_
  rw [c1,D.1,D.2,D'.1,one_mul,mul_zero,mul_zero,zero_mul,add_zero,add_zero,add_zero]

theorem actualNewton_far_squared_radial_exact (T : ℝ) (hT : 0<T) :
    Integrable (fun x : SpaceModel=>(Ioi T).indicator (fun r=>((r^3)⁻¹)^2) ‖x‖)
      (volume : Measure SpaceModel) := by
  have h := (actualNewton_full_farHolder_radial (-2:ℝ) (T/2) (by norm_num) (by positivity)).1
  have E : (fun x : SpaceModel=>graphNewtonFarHolder (-2) (T/2) ‖x‖)=
      fun x=>(Ioi T).indicator (fun r=>((r^3)⁻¹)^2) ‖x‖ := by
    funext x
    unfold graphNewtonFarHolder
    rw [show 2*(T/2)=T by ring]
    by_cases hx : ‖x‖∈Ioi T
    · have a : 0<‖x‖ := hT.trans hx
      rw [indicator_of_mem hx,indicator_of_mem hx,show (-2:ℝ)-4= -(6:ℝ) by norm_num,
        Real.rpow_neg a.le,show ‖x‖^(6:ℝ)=‖x‖^(6:ℕ) from Real.rpow_natCast ‖x‖ 6,
        inv_pow,←pow_mul]

    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  rwa [E] at h

theorem actualNewton_cutoff_Hessian_energy_identity
    (v : SpaceModel→ℝ) (hv : ContDiff ℝ ∞ v) (T C : ℝ) (hT : 0<T) (hC : 0≤C)
    (hTail : ∀ r≥T+1,∀ x, T<‖x‖→∀ i j : Ix3,
      |graphCoreHessian (fun y=>actualNewtonEnergyScaledCut r y*v y) x i j|≤C*(‖x‖^3)⁻¹) :
    (∫ x,∑ i : Ix3,∑ j : Ix3,(graphCoreHessian v x i j)^2)=
      ∫ x,(graphCoreLaplacian v x)^2 := by
  let r := fun k : ℕ=>T+1+(k:ℝ)
  let W := fun k y=>actualNewtonEnergyScaledCut (r k) y*v y
  have hRn (k : ℕ) : T+1≤r k := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hR (k : ℕ) : 0<r k := by have := hRn k; linarith only [this,hT]
  have hSmooth (k : ℕ) : ContDiff ℝ ∞ (W k) :=
    ((actualNewton_energy_scaled_cut_smooth_and_compact (hR k)).1.mul hv)
  have hComp (k : ℕ) : HasCompactSupport (W k) :=
    (actualNewton_energy_scaled_cut_smooth_and_compact (hR k)).2.mul_right
  let H := fun (u : SpaceModel→ℝ) (x : SpaceModel) => ∑ i : Ix3,∑ j : Ix3,(graphCoreHessian u x i j)^2
  let L := fun (u : SpaceModel→ℝ) (x : SpaceModel) => (graphCoreLaplacian u x)^2
  have cH (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) : Continuous (H u) :=
    continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>
      (graphCoreHessian_smooth u hu i j).continuous.pow _))
  have cL (u : SpaceModel→ℝ) (hu : ContDiff ℝ ∞ u) : Continuous (L u) :=
    (continuous_finsetSum _ (fun i _=>(graphCoreHessian_smooth u hu i i).continuous)).pow _
  have grow (x : SpaceModel) : ∀ᶠ k : ℕ in atTop,‖x‖<r k := by
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop n] with k hk
    have h := (Nat.cast_le.mpr hk : (n:ℝ)≤(k:ℝ))
    dsimp only [r]
    linarith only [hn,h,hT]
  have hEq (k : ℕ) (x : SpaceModel) (hx : ‖x‖ <r k) :
      H (W k) x=H v x ∧ L (W k) x=L v x := by
    have raw (i j : Ix3) : graphCoreHessian (W k) x i j=graphCoreHessian v x i j :=
      actualNewton_energy_cut_same_Hessian_interior v hv (r k) (hR k) x hx i j
    simp only [H,L,graphCoreLaplacian,raw,and_self]
  let A := closedBall (0:SpaceModel) T
  let g := fun x : SpaceModel=>A.indicator (fun y=>H v y+L v y) x+
    (9*C^2)*(Ioi T).indicator (fun q=>((q^3)⁻¹)^2) ‖x‖
  have gI : Integrable g :=
    ((integrable_indicator_iff measurableSet_closedBall).2
      (((cH v hv).add (cL v hv)).continuousOn.integrableOn_compact (isCompact_closedBall _ _))).add
    ((actualNewton_far_squared_radial_exact T hT).const_mul _)
  have HB (k : ℕ) (x : SpaceModel) : |H (W k) x|≤g x ∧ |L (W k) x|≤g x := by
    have nonH (u : SpaceModel→ℝ) : 0≤H u x:= Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    have nonL (u : SpaceModel→ℝ) : 0≤L u x := sq_nonneg _
    rw [abs_of_nonneg (nonH _),abs_of_nonneg (nonL _)]
    by_cases xA : x∈A
    · have hx : ‖x‖≤T := by simpa only [A,mem_closedBall,dist_zero_right] using xA
      have Hs := hEq k x (by linarith only [hx,hRn k])
      have hX : ‖x‖∉Ioi T := not_lt_of_ge hx
      simp only [g,indicator_of_mem xA,indicator_of_notMem hX,mul_zero,add_zero,Hs.1,Hs.2]
      exact ⟨le_add_of_nonneg_right (nonL _),le_add_of_nonneg_left (nonH _)⟩
    · have hX : T<‖x‖ := by simpa only [A,mem_closedBall,dist_zero_right,not_le] using xA
      let B := C*(‖x‖^3)⁻¹
      have hb : 0≤B := by dsimp [B]; positivity
      have raw := hTail (r k) (hRn k) x hX
      have e : g x=9*B^2 := by
        simp only [g,indicator_of_notMem xA,indicator_of_mem (show ‖x‖∈Ioi T from hX),zero_add,B]
        ring
      rw [e]
      constructor
      · calc
          H (W k) x ≤ (∑ _i : Ix3,∑ _j : Ix3,B^2) := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro j _
            have Y := (sq_le_sq₀ (abs_nonneg _) hb).2 (raw i j)
            rwa [sq_abs] at Y
          _ = _ := by simp; ring
      · have hsum : |graphCoreLaplacian (W k) x|≤3*B := by
          calc
            _ ≤ ∑ i : Ix3,|graphCoreHessian (W k) x i i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Ix3,B := Finset.sum_le_sum (fun i _=>raw i i)
            _ = _ := by simp
        have k := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤3*B)).2 hsum
        rw [sq_abs] at k
        exact k.trans_eq (by ring)
  have tH : Tendsto (fun n=>∫ x,H (W n) x) atTop (𝓝 (∫ x,H v x)) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro n; exact (cH _ (hSmooth n)).aestronglyMeasurable
    · exact gI
    · intro n; exact Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using (HB n x).1)
    · exact Eventually.of_forall (fun x=>tendsto_const_nhds.congr'
        ((grow x).mono (fun n hn=>(hEq n x hn).1.symm)))
  have tL : Tendsto (fun n=>∫ x,L (W n) x) atTop (𝓝 (∫ x,L v x)) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro n; exact (cL _ (hSmooth n)).aestronglyMeasurable
    · exact gI
    · intro n; exact Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using (HB n x).2)
    · exact Eventually.of_forall (fun x=>tendsto_const_nhds.congr'
        ((grow x).mono (fun n hn=>(hEq n x hn).2.symm)))
  have e' (n : ℕ) : (∫ x,H (W n) x)=∫ x,L (W n) x :=
    actualGraph_full_Hessian_L2_trace_identity (W n) (hSmooth n) (hComp n)
  exact tendsto_nhds_unique tH (tL.congr' (Eventually.of_forall (fun n=>(e' n).symm)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_energy_cut_same_Hessian_interior
#print axioms EMClassification.Tod4.actualNewton_far_squared_radial_exact
#print axioms EMClassification.Tod4.actualNewton_cutoff_Hessian_energy_identity
