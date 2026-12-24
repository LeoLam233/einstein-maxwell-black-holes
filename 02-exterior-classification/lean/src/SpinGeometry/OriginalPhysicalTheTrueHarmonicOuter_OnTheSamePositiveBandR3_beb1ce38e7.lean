import C30RTod5TheActualCanonicalCartesianOuterModelHasOnePhysicalNegativeTimeMarginOnEveryClosedPositiveBand

/-! This is the outer comparison-lapse read, in the unaltered harmonic
Cartesian time of the fixed unit ADM receipt. The flat value is computed
from the actual canonical time component and the actual conformal L.
The error estimate needs only the three true first derivatives of the
same graph, not higher jets or a separately chosen normal observer. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "M₄" => (Matrix Ix4 Ix4 ℝ)

def c30rTod2HarmonicOuterWrittenPressure (G : M₄) (v : Ix3→ℝ) : ℝ :=
  stationaryGraphPressure (fun _=>G) (fun _=>v) 0

def c30rTod2HarmonicOuterWrittenBaseLapse (G : M₄) (v : Ix3→ℝ) (L : ℝ) : ℝ :=
  L^((1:ℝ)/3)/Real.sqrt (c30rTod2HarmonicOuterWrittenPressure G v)

theorem c30rTod2_the_true_unit_harmonic_flat_end_has_base_lapse_exactly_one_plus_the_physical_parameter_over_two
    (s : ℝ) (s₀ : 0<s) :
    let G := c30rTod5CanonicalUnitOuterCartesianModel s
    let L := s*(1+s)/2
    0<c30rTod2HarmonicOuterWrittenPressure G 0 ∧
      c30rTod2HarmonicOuterWrittenBaseLapse G 0 L=(1+s)/2 := by
  intro G L
  let q := c30rTod5TrueADMEndQ s
  let H := c30rTod5TrueADMEndH s
  let a := H*(1/q)^2
  let b := L^((1:ℝ)/3)
  have Lp : 0<L := by unfold L; positivity
  have qp : 0<q := by unfold q c30rTod5TrueADMEndQ; positivity
  have Hp : 0<H := by unfold H c30rTod5TrueADMEndH; positivity
  have ap : 0<a := mul_pos Hp (sq_pos_of_pos (one_div_pos.mpr qp))
  have bp : 0<b := Real.rpow_pos_of_pos Lp _
  have det : G.det<0 :=
    (c30rTod5_the_actual_cartesian_cap_model_has_its_true_affine_time_and_complete_lorentz_sign_at_each_positive_parameter s s₀).1
  have row0 : G 0 0= -a := by
    change H*(-(1/q)^2)=-(H*(1/q)^2)
    ring
  have rowS (j : Ix3) : G 0 j.succ=0 := by
    simp [G,c30rTod5CanonicalUnitOuterCartesianModel,c30rTod5ActualTimeSpatialBlock]
  have m : (G*G⁻¹) 0 0=(-a)*(G⁻¹) 0 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_succ,row0]
    simp only [rowS,zero_mul,Finset.sum_const_zero,add_zero]
  have e : (G*G⁻¹) 0 0=1 := by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det.ne)]
    simp
  have i : -(G⁻¹) 0 0=1/a := by
    apply (eq_div_iff ap.ne').mpr
    nlinarith only [m,e]
  have pp : c30rTod2HarmonicOuterWrittenPressure G 0=1/a := by
    unfold c30rTod2HarmonicOuterWrittenPressure stationaryGraphPressure
    simpa using i
  have bsq : b^2=L^((2:ℝ)/3) := by
    unfold b
    rw [pow_two,←Real.rpow_add Lp]
    norm_num
  have canc : L^(-(2:ℝ)/3)*L^((2:ℝ)/3)=1 := by
    rw [←Real.rpow_add Lp]
    norm_num
  have Ax : a*(q/s*b)^2=1 := by
    change (s^2*L^(-(2:ℝ)/3)*(1/q)^2)*(q/s*b)^2=1
    rw [mul_pow,bsq]
    calc
      _=(L^(-(2:ℝ)/3)*L^((2:ℝ)/3))*(s^2*(1/q)^2*(q/s)^2) := by ring
      _=1 := by rw [canc,one_mul]; field_simp [s₀.ne',qp.ne'] <;> ring
  have sq : (q/s*b)^2=1/a := by
    apply (eq_div_iff ap.ne').mpr
    rw [mul_comm]
    exact Ax
  have R : Real.sqrt (c30rTod2HarmonicOuterWrittenPressure G 0)=q/s*b := by
    rw [pp,←sq,Real.sqrt_sq_eq_abs,abs_of_pos (mul_pos (div_pos qp s₀) bp)]
  refine ⟨pp.symm ▸ one_div_pos.mpr ap,?_⟩
  unfold c30rTod2HarmonicOuterWrittenBaseLapse
  rw [R]
  change b/(q/s*b)=(1+s)/2
  have f : b/(q/s*b)=s/q := by
    field_simp [bp.ne',s₀.ne',qp.ne'] <;> ring
  rw [f]
  unfold q c30rTod5TrueADMEndQ
  field_simp [s₀.ne',show 1+s≠0 by positivity] <;> ring

local notation "E" => (ℝ×M₄×(Ix3→ℝ)×ℝ)

private theorem real_outer_pressure_is_continuous_on_its_genuine_inverse_room :
    let U : Set E := {z|z.2.1.det≠0}
    ContinuousOn (fun z : E=>c30rTod2HarmonicOuterWrittenPressure z.2.1 z.2.2.1) U := by
  intro U
  let G : E→M₄ := fun z=>z.2.1
  have gc : ContDiff ℝ ∞ G := contDiff_snd.fst
  have slot (i j : Ix4) : ContDiffOn ℝ ∞ (fun z : E=>G z i j) U :=
    ((contDiff_pi.mp (contDiff_pi.mp gc i) j)).contDiffOn
  have gr (i j : Ix4) : ContinuousOn (fun z : E=>(G z)⁻¹ i j) U :=
    (actualMatrix_inverse_coefficient_contDiffOn U G slot (fun _ Z=>Z) i j).continuousOn
  have v (i : Ix3) : ContinuousOn (fun z : E=>z.2.2.1 i) U :=
    ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn
  unfold c30rTod2HarmonicOuterWrittenPressure stationaryGraphPressure
  exact ((continuousOn_const.sub (gr 0 0)).add (continuousOn_const.mul
        (continuousOn_finset_sum _ (fun i _=>(gr 0 i.succ).mul (v i))))).sub
    (continuousOn_finset_sum _ (fun i _=>continuousOn_finset_sum _ (fun j _=>
      ((gr i.succ j.succ).mul (v i)).mul (v j))))

/-- One tolerance for the original metric, the three actual harmonic
slopes and the actual conformal factor pays the base-lapse comparison
used on every genuine far sphere of that same selected positive band. -/
theorem c30rTod2_a_single_true_harmonic_first_jet_tolerance_controls_the_base_lapse_on_the_entire_fixed_positive_parameter_band
    (δ η : ℝ) (δp : 0<δ) (ηp : 0<η) :
    ∃ ε>0,∀ s∈Icc δ (1:ℝ),∀ (G : M₄) (v : Ix3→ℝ) (L : ℝ),
      dist G (c30rTod5CanonicalUnitOuterCartesianModel s)<ε →
      dist v 0<ε → dist L (s*(1+s)/2)<ε →
      G.det≠0 ∧ 0<L ∧ 0<c30rTod2HarmonicOuterWrittenPressure G v ∧
        |c30rTod2HarmonicOuterWrittenBaseLapse G v L-(1+s)/2|<η := by
  let U : Set E := {z|z.2.1.det≠0}
  let P : E→ℝ := fun z=>c30rTod2HarmonicOuterWrittenPressure z.2.1 z.2.2.1
  let ell : E→ℝ := fun z=>z.2.2.2
  let R : E→ℝ := fun z=>c30rTod2HarmonicOuterWrittenBaseLapse z.2.1 z.2.2.1 z.2.2.2
  let B : E→ℝ := fun z=>(1+z.1)/2
  have d : Continuous (fun z : E=>z.2.1.det) := by fun_prop
  have ec : Continuous ell := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have bc : Continuous B := by unfold B; fun_prop
  have uo : IsOpen U := (isOpen_compl_singleton (x:=(0:ℝ))).preimage d
  have pc : ContinuousOn P U := real_outer_pressure_is_continuous_on_its_genuine_inverse_room
  let V := (U∩P⁻¹' Ioi (0:ℝ))∩ell⁻¹' Ioi (0:ℝ)
  have vo : IsOpen V := (pc.isOpen_inter_preimage uo isOpen_Ioi).inter (isOpen_Ioi.preimage ec)
  have rc : ContinuousOn R V := by
    change ContinuousOn (fun z=>ell z^((1:ℝ)/3)/Real.sqrt (P z)) V
    exact (ec.continuousOn.rpow_const (fun z Z=>Or.inl (ne_of_gt Z.2))).div
      ((pc.mono (fun z Z=>Z.1.1)).sqrt) (fun z Z=>(Real.sqrt_pos.mpr Z.1.2).ne')
  let O := V∩(fun z=>|R z-B z|)⁻¹' Iio η
  have oo : IsOpen O := ((rc.sub bc.continuousOn).abs).isOpen_inter_preimage vo isOpen_Iio
  let g : ℝ→E := fun s=>(s,c30rTod5CanonicalUnitOuterCartesianModel s,0,s*(1+s)/2)
  have gg : ContinuousOn g (Icc δ (1:ℝ)) :=
    continuous_id.continuousOn.prodMk
      ((c30rTod5_the_true_cartesian_outer_canonical_model_is_continuous_on_each_positive_parameter_band δ δp).prodMk
        (continuous_const.continuousOn.prodMk (by fun_prop)))
  have sub : g '' Icc δ (1:ℝ)⊆O := by
    rintro _ ⟨s,S,rfl⟩
    have s₀ : 0<s := δp.trans_le S.1
    obtain ⟨pp,pay⟩ := c30rTod2_the_true_unit_harmonic_flat_end_has_base_lapse_exactly_one_plus_the_physical_parameter_over_two s s₀
    have det := (c30rTod5_the_actual_cartesian_cap_model_has_its_true_affine_time_and_complete_lorentz_sign_at_each_positive_parameter s s₀).1
    refine ⟨⟨⟨det.ne,pp⟩,by change 0<s*(1+s)/2; positivity⟩,?_⟩
    change |c30rTod2HarmonicOuterWrittenBaseLapse (c30rTod5CanonicalUnitOuterCartesianModel s)
      0 (s*(1+s)/2)-(1+s)/2|<η
    rw [pay,sub_self,abs_zero]
    exact ηp
  obtain ⟨ε,e,nb⟩ := (isCompact_Icc.image_of_continuousOn gg).exists_thickening_subset_open oo sub
  refine ⟨ε,e,?_⟩
  intro s S G v L hg hv hL
  let z : E := (s,G,v,L)
  have far : dist z (g s)<ε := by
    change dist (s,G,v,L) (s,c30rTod5CanonicalUnitOuterCartesianModel s,0,s*(1+s)/2)<ε
    simp only [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨e,hg,hv,hL⟩
  have oz : z∈O := nb (Metric.ball_subset_thickening (mem_image_of_mem g S) ε (Metric.mem_ball.mpr far))
  exact ⟨oz.1.1.1,oz.1.2,oz.1.1.2,oz.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_true_unit_harmonic_flat_end_has_base_lapse_exactly_one_plus_the_physical_parameter_over_two
#print axioms EMClassification.Tod4.c30rTod2_a_single_true_harmonic_first_jet_tolerance_controls_the_base_lapse_on_the_entire_fixed_positive_parameter_band

