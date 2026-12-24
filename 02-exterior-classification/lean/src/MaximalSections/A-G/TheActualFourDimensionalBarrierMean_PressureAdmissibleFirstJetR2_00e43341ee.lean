import C30RSeat03CornerCutTensor
import TOD4_GRAPH_MEAN_CURVATURE_R8

namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

abbrev C30RTod5BarrierSlot := Matrix Ix4 Ix4 ℝ × (Ix3→ℝ)
abbrev C30RTod5BarrierFirstJet := C30RTod5BarrierSlot × (Ix4→C30RTod5BarrierSlot)

def c30rTod5BarrierSlotPressure (b : C30RTod5BarrierSlot) : ℝ :=
  stationaryGraphPressure (fun _=>b.1) (fun _=>b.2) 0

def c30rTod5BarrierSlotDomain : Set C30RTod5BarrierSlot :=
  {b | b.1.det<0 ∧ 0<c30rTod5BarrierSlotPressure b}

def c30rTod5NativeWeightedBarrierSlot (i : Ix4) (b : C30RTod5BarrierSlot) : ℝ :=
  let q := b.1⁻¹
  Real.sqrt (-b.1.det)*((∑ j : Ix3,q i j.succ*b.2 j)-q i 0)/Real.sqrt (c30rTod5BarrierSlotPressure b)

def c30rTod5BarrierFirstJetDomain : Set C30RTod5BarrierFirstJet :=
  c30rTod5BarrierSlotDomain ×ˢ univ

def c30rTod5NativeBarrierMeanFromFirstJet (b : C30RTod5BarrierFirstJet) : ℝ :=
  (∑ i : Ix4,(fderiv ℝ (c30rTod5NativeWeightedBarrierSlot i) b.1) (b.2 i)) / Real.sqrt (-b.1.1.det)

private theorem c30rTod5BarrierSlotMetricLift (i j : Ix4) :
    ContDiff ℝ ∞ (fun u : C30RTod5BarrierSlot=>u.1 i j) := by
  let r : Matrix Ix4 Ix4 ℝ→L[ℝ](Ix4→ℝ) := ContinuousLinearMap.proj i
  let c : (Ix4→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj j
  exact (c.comp r).contDiff.comp contDiff_fst

private theorem c30rTod5BarrierSlotSlopeLift (i : Ix3) :
    ContDiff ℝ ∞ (fun u : C30RTod5BarrierSlot=>u.2 i) :=
  (show (Ix3→ℝ)→L[ℝ]ℝ from ContinuousLinearMap.proj i).contDiff.comp contDiff_snd

/-- Mean curvature on the native barrier is a smooth scalar of the literal
metric, slope and their first directional derivatives. The open domain is
produced by negative determinant and positive graph pressure, not by a
second perturbative bound or a larger domain touching the null cone. -/
theorem c30rTod5_the_native_barrier_mean_is_smooth_on_its_own_pressure_admissible_first_jet_domain :
    IsOpen c30rTod5BarrierSlotDomain ∧ IsOpen c30rTod5BarrierFirstJetDomain ∧
    (∀ i,ContDiffOn ℝ ∞ (c30rTod5NativeWeightedBarrierSlot i) c30rTod5BarrierSlotDomain) ∧
    ContDiffOn ℝ ∞ c30rTod5NativeBarrierMeanFromFirstJet c30rTod5BarrierFirstJetDomain := by
  let B := C30RTod5BarrierSlot
  let V : Set B := {u | u.1.det<0}
  let O := c30rTod5BarrierSlotDomain
  let J := c30rTod5BarrierFirstJetDomain
  have detS : ContDiff ℝ ∞ (fun u : B=>u.1.det) := contDiffOn_univ.mp
    (actualMatrix_det_contDiffOn (univ:Set B) Prod.fst
      (fun i j=>(c30rTod5BarrierSlotMetricLift i j).contDiffOn))
  have vO : IsOpen V := isOpen_lt detS.continuous continuous_const
  have is (i j : Ix4) : ContDiffOn ℝ ∞ (fun u : B=>u.1⁻¹ i j) V :=
    actualMatrix_inverse_coefficient_contDiffOn V Prod.fst
      (fun i j=>(c30rTod5BarrierSlotMetricLift i j).contDiffOn)
      (fun z U=>(show z.1.det<0 from U).ne) i j
  have ps (i : Ix3) : ContDiffOn ℝ ∞ (fun u : B=>u.2 i) V :=
    (c30rTod5BarrierSlotSlopeLift i).contDiffOn
  have row (i : Ix4) : ContDiffOn ℝ ∞ (fun u : B=>∑ j:Ix3,u.1⁻¹ i j.succ*u.2 j) V :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room V Finset.univ _
      (fun j _=>(is i j.succ).mul (ps j))
  have curl : ContDiffOn ℝ ∞ (fun u : B=>∑ i:Ix3,∑ j:Ix3,u.1⁻¹ i.succ j.succ*u.2 i*u.2 j) V :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room V Finset.univ _
      (fun i _=>actualGraph_smooth_sum_of_native_coefficients_on_exact_room V Finset.univ _
        (fun j _=>((is i.succ j.succ).mul (ps i)).mul (ps j)))
  have P : ContDiffOn ℝ ∞ c30rTod5BarrierSlotPressure V :=
    ((contDiffOn_const.sub (is 0 0)).add (contDiffOn_const.mul (row 0))).sub curl
  have oO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro x X
    have XV : x∈V := X.1
    filter_upwards [vO.mem_nhds XV,
      (P.continuousOn.continuousAt (vO.mem_nhds XV)).eventually (lt_mem_nhds X.2)] with y Y H
    exact ⟨Y,H⟩
  have oJ : IsOpen J := oO.prod isOpen_univ
  have s : O⊆V := fun _ h=>h.1
  have dn : ContDiffOn ℝ ∞ (fun u : B=>Real.sqrt (-u.1.det)) O :=
    detS.contDiffOn.neg.sqrt (fun u U=>neg_ne_zero.mpr (show u.1.det<0 from U.1).ne)
  have pp : ContDiffOn ℝ ∞ (fun u : B=>Real.sqrt (c30rTod5BarrierSlotPressure u)) O :=
    (P.mono s).sqrt (fun u U=>(show 0<c30rTod5BarrierSlotPressure u from U.2).ne')
  have flux (i : Ix4) : ContDiffOn ℝ ∞ (c30rTod5NativeWeightedBarrierSlot i) O :=
    (dn.mul (((row i).sub (is i 0)).mono s)).div pp
      (fun u U=>Real.sqrt_ne_zero'.mpr U.2)
  have rd (i : Ix4) : ContDiffOn ℝ ∞ (fun z : C30RTod5BarrierFirstJet=>z.2 i) J :=
    ((show (Ix4→B)→L[ℝ]B from ContinuousLinearMap.proj i).contDiff.comp contDiff_snd).contDiffOn
  have R (i : Ix4) : ContDiffOn ℝ ∞ (fun z : C30RTod5BarrierFirstJet=>
      fderiv ℝ (c30rTod5NativeWeightedBarrierSlot i) z.1 (z.2 i)) J :=
    (((flux i).fderiv_of_isOpen oO (m:=∞) (by simp)).comp contDiffOn_fst (fun _ U=>U.1)).clm_apply (rd i)
  refine ⟨oO,oJ,flux,?_⟩
  exact (actualGraph_smooth_sum_of_native_coefficients_on_exact_room J Finset.univ _ (fun i _=>R i)).div
    (dn.comp contDiffOn_fst (fun _ U=>U.1))
    (fun z Z=>Real.sqrt_ne_zero'.mpr (neg_pos.mpr Z.1.1))

/-- The smooth scalar above reads the four-dimensional weighted divergence
of the actual normal. It uses the same real physical metric and slope
fields in the original adapted chart at every event, including the time
derivative when that chart is only corotating. -/
theorem c30rTod5_the_actual_coordinate_mean_curvature_is_exactly_its_own_admissible_native_first_jet_scalar
    (G : Cov2) (q : GraphSlopeField) (U : Set SpaceTimeModel) (UO : IsOpen U)
    (gc : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) U)
    (qc : ∀ j,ContDiffOn ℝ ∞ (fun x=>q x j) U)
    (valid : ∀ y∈U,(G y).det<0 ∧ 0<stationaryGraphPressure G q y)
    (x : SpaceTimeModel) (X : x∈U) (S : (G x).transpose=G x) :
    let f : SpaceTimeModel→C30RTod5BarrierSlot := fun y=>(G y,q y)
    c30rTod5NativeBarrierMeanFromFirstJet (f x,fun i=>fderiv ℝ f x (eAxis i))=
      chartVectorDivergence G (stationaryGraphNormalCoord G q) x := by
  intro f
  have XN : (G x).det<0 := (valid x X).1
  have P : 0<stationaryGraphPressure G q x := (valid x X).2
  have dG (i j : Ix4) : DifferentiableAt ℝ (fun y=>G y i j) x :=
    ((gc i j).contDiffAt (UO.mem_nhds X)).differentiableAt (by simp)
  have dq (j : Ix3) : DifferentiableAt ℝ (fun y=>q y j) x :=
    ((qc j).contDiffAt (UO.mem_nhds X)).differentiableAt (by simp)
  have fg : DifferentiableAt ℝ G x := differentiableAt_pi.mpr
    (fun i=>differentiableAt_pi.mpr (fun j=>dG i j))
  have fp : DifferentiableAt ℝ q x := differentiableAt_pi.mpr dq
  have df : DifferentiableAt ℝ f x := fg.prodMk fp
  have inv (i j : Ix4) : DifferentiableAt ℝ (fun y=>(G y)⁻¹ i j) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn U G gc
      (fun y Y=>(valid y Y).1.ne) i j).contDiffAt (UO.mem_nhds X)).differentiableAt (by simp)
  have fn (i : Ix4) := stationaryGraphNormalCoord_differentiable G q x inv dq P i
  have w := chartVolume_weighted_actual G (stationaryGraphNormalCoord G q) x dG S XN fn
  have vo : chartVolumeDensity G x=Real.sqrt (-(G x).det) := by
    unfold chartVolumeDensity
    rw [abs_of_neg XN]
  have v₀ : 0<Real.sqrt (-(G x).det) := Real.sqrt_pos.2 (neg_pos.mpr XN)
  obtain ⟨OO,_,FF,_⟩ := c30rTod5_the_native_barrier_mean_is_smooth_on_its_own_pressure_admissible_first_jet_domain
  have A : f x∈c30rTod5BarrierSlotDomain := ⟨XN,P⟩
  change _/Real.sqrt (-(G x).det)=_
  apply (div_eq_iff v₀.ne').2
  rw [←vo,mul_comm,←w]
  apply Finset.sum_congr rfl
  intro i _
  have fc := ((FF i).contDiffAt (OO.mem_nhds A)).differentiableAt (by simp)
  have win : (c30rTod5NativeWeightedBarrierSlot i∘f)=ᶠ[𝓝 x]
      (fun y=>chartVolumeDensity G y*stationaryGraphNormalCoord G q y i) := by
    filter_upwards [UO.mem_nhds X] with y Y
    unfold c30rTod5NativeWeightedBarrierSlot chartVolumeDensity stationaryGraphNormalCoord
    change Real.sqrt (-(G y).det)*(_-_)/_ = Real.sqrt |(G y).det| * (_/_)
    rw [abs_of_neg (valid y Y).1,mul_div_assoc]
    rfl
  change (fderiv ℝ (c30rTod5NativeWeightedBarrierSlot i) (f x)) (fderiv ℝ f x (eAxis i)) =
    fderiv ℝ (fun y=>chartVolumeDensity G y*stationaryGraphNormalCoord G q y i) x (eAxis i)
  rw [←win.fderiv_eq,fderiv_comp x fc df,ContinuousLinearMap.comp_apply] <;> rfl

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_barrier_mean_is_smooth_on_its_own_pressure_admissible_first_jet_domain
#print axioms EMClassification.Tod4.c30rTod5_the_actual_coordinate_mean_curvature_is_exactly_its_own_admissible_native_first_jet_scalar