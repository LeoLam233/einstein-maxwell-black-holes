import C30RSeatSpin.OriginalPhysicalTheSamePositiveFinalCylinderAndNegativeAmbientLimitsPayItsActualGraphPressureAndInverseR2
import C30RSeatSpin.OriginalPhysicalTheSameMovingFixedAlphaFinalGraphSamplesItsOwnUniformOriginalSpacetimeFieldLimitsR2

/-! A fixed-alpha graph does not need a separate estimate for its inverse
metric or pressure. The true ambient family is first sampled at the
moving graph events, not compared at an artificial zero-time graph.
The physical height and its first derivative converge to zero, so the
actual sheared spatial Gram tends to the spatial restriction of the
same Lorentzian ambient limit. One positive cylindrical Gram therefore
gives both prices for the physical graph. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 StationaryRicci ChartCovariance ContinuousLinearMap
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "Y" => SpaceModel
local notation "M₄" => (Matrix Ix4 Ix4 ℝ)
local notation "M₃" => (Matrix Ix3 Ix3 ℝ)

private theorem sameScaleProductLimit {I X₀ A B : Type*} [UniformSpace A] [UniformSpace B]
    {l : Filter I} {K : Set X₀}
    {f : I→X₀→A} {g : I→X₀→B} {f₀ : X₀→A} {g₀ : X₀→B}
    (hf : TendstoUniformlyOn f f₀ l K) (hg : TendstoUniformlyOn g g₀ l K) :
    TendstoUniformlyOn (fun n x=>(f n x,g n x)) (fun x=>(f₀ x,g₀ x)) l K :=
  fun U hU=>tendsto_diag.eventually ((hf.prodMk hg) U hU)

private def trueGraphShearBlock (a : M₄ × (Ix3→ℝ)) : M₃ :=
  actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric a.1 a.2)

private theorem trueGraphShearBlockContinuous : Continuous trueGraphShearBlock := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have eval (a b : Ix4) : Continuous (fun g : M₄=>g a b) :=
    (continuous_apply b).comp (continuous_apply a)
  have L (a b : Ix4) : Continuous (fun p : M₄ × (Ix3→ℝ)=>p.1 a b) :=
    (eval a b).comp (continuous_fst : Continuous (Prod.fst : M₄ × (Ix3→ℝ)→M₄))
  have R (k : Ix3) : Continuous (fun p : M₄ × (Ix3→ℝ)=>p.2 k) :=
    (continuous_apply k).comp continuous_snd
  have T : Continuous (fun p : M₄ × (Ix3→ℝ)=>
      p.1 i.succ j.succ+p.1 i.succ 0*p.2 j+p.1 0 j.succ*p.2 i+p.1 0 0*p.2 i*p.2 j) :=
    (((L i.succ j.succ).add ((L i.succ 0).mul (R j))).add ((L 0 j.succ).mul (R i))).add
      (((L 0 0).mul (R i)).mul (R j))
  convert T using 1
  funext p
  exact c30rTod5_the_actual_sheared_graph_metric_has_the_same_original_four_physical_pullback_terms p.1 p.2 i j

private theorem the_true_fixed_alpha_graph_immersion_converges_to_its_own_zero_height_writer
    {I : Type*} (l : Filter I) (K : Set Y) (Kc : IsCompact K)
    (u : I→Y→ℝ) (u0 : TendstoUniformlyOn u (fun _=>0) l K) :
    let z₀ := actualGraphTiltedRepackImmersion (fun _=>0)
    ContinuousOn z₀ K ∧
      TendstoUniformlyOn (fun n=>actualGraphTiltedRepackImmersion (u n)) z₀ l K := by
  intro z₀
  let P₀ := fun x : Y=>((0:ℝ),x)
  have Pc : ContinuousOn P₀ K := (continuous_const.prodMk continuous_id).continuousOn
  let R := actualAxisRepack.symm
  have rc : Continuous R := R.continuous
  have diag : TendstoUniformlyOn (fun _ : I=>(id : Y→Y)) id l K :=
    fun _ h=>Filter.Eventually.of_forall (fun _ _ _=>refl_mem_uniformity h)
  exact ⟨rc.comp_continuousOn Pc,
    the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read K Kc l
      (fun n x=>(u n x,x)) P₀ Pc (sameScaleProductLimit u0 diag)
      univ isOpen_univ (fun _ _=>mem_univ _) R rc.continuousOn⟩

theorem the_same_actual_fixed_alpha_heights_and_their_true_lorentzian_limit_pay_their_own_induced_pressure_and_inverse
    {I : Type*} (l : Filter I)
    (K : Set Y) (B : Set X) (Kc : IsCompact K)
    (u : I→Y→ℝ) (u0 : TendstoUniformlyOn u (fun _=>0) l K)
    (d0 : TendstoUniformlyOn (fun n=>fderiv ℝ (u n)) (fun _=>0) l K)
    (G : I→Cov2) (G₀ : Cov2)
    (gc : ContinuousOn G₀ B) (gn : ∀z∈B,(G₀ z).det<0)
    (glim : TendstoUniformlyOn G G₀ l B)
    (sy : ∀ᶠ n in l,∀z∈B,(G n z).transpose=G n z)
    (visit0 : MapsTo (actualGraphTiltedRepackImmersion (fun _=>0)) K (interior B))
    (hp : ∀x∈K,0<(c30rTod5NativeScaledInducedMetric G₀ (fun _=>0) x).det) :
    let z := fun n=>actualGraphTiltedRepackImmersion (u n)
    let s := fun n x i=>normCutSpatialPartial (u n) x i
    let h₀ := c30rTod5NativeScaledInducedMetric G₀ (fun _=>0)
    ContinuousOn h₀ K ∧
    TendstoUniformlyOn (fun n=>c30rTod5NativeScaledInducedMetric (G n) (u n)) h₀ l K ∧
      ∃C p₀ : ℝ,0≤C ∧ 0<p₀ ∧ ∀ᶠ n in l,MapsTo (z n) K (interior B) ∧
        ∀x∈K,let A := G n (z n x);
          IsUnit A.det ∧ A.transpose=A ∧ (∀i j,|A⁻¹ i j|≤C) ∧
          p₀≤-((actualFillingGraphShearedMetric A (s n x))⁻¹) 0 0 := by
  intro z s h₀
  let Z₀ := actualGraphTiltedRepackImmersion (fun _=>0)
  obtain ⟨c,zc⟩ := the_true_fixed_alpha_graph_immersion_converges_to_its_own_zero_height_writer l K Kc u u0
  obtain ⟨inside,moving⟩ :=
    the_same_old_uniform_ambient_field_limit_is_read_on_the_actual_moving_graph_when_the_late_physical_events_stay_in_its_buffer
      K Kc l z Z₀ c zc B (interior B) isOpen_interior interior_subset visit0 G G₀
      (gc.mono interior_subset) glim
  let gm := fun n=>G n ∘ z n
  let g₀ := G₀ ∘ Z₀
  have gcont : ContinuousOn g₀ K :=
    gc.comp c (fun x hx=>interior_subset (visit0 hx))
  let slope := fun L : Y→L[ℝ]ℝ=>fun i : Ix3=>L (endUnitAxis i)
  have sc : Continuous slope := continuous_pi (fun i=>(ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).continuous)
  have scv : TendstoUniformlyOn s (fun _=>0) l K := by
    have sl₀ : slope (0 : Y→L[ℝ]ℝ)=0 := by
      funext i
      simp [slope]
    have out := the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read K Kc l
      (fun n=>fderiv ℝ (u n)) (fun _=>0) continuousOn_const d0 univ isOpen_univ
      (fun _ _=>mem_univ _) slope sc.continuousOn
    change TendstoUniformlyOn (fun n x=>slope (fderiv ℝ (u n) x)) (fun _=>slope 0) l K at out
    rw [sl₀] at out
    exact out
  let pair := fun n x=>(gm n x,s n x)
  let pair₀ := fun x=>(g₀ x,(0 : Ix3→ℝ))
  have pc : ContinuousOn pair₀ K := gcont.prodMk continuousOn_const
  have S₀ (x : Y) : (fun i=>normCutSpatialPartial (fun _ : Y=>(0:ℝ)) x i)=(0 : Ix3→ℝ) := by
    funext i
    simp [normCutSpatialPartial]
  have E₀ : (trueGraphShearBlock ∘ pair₀)=h₀ := by
    funext x
    change actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G₀ (Z₀ x)) 0)=
      actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G₀ (Z₀ x))
        (fun i=>normCutSpatialPartial (fun _ : Y=>(0:ℝ)) x i))
    rw [S₀]
  have sh : TendstoUniformlyOn (fun n=>c30rTod5NativeScaledInducedMetric (G n) (u n)) h₀ l K := by
    have tr := the_same_compact_limit_transports_uniformly_through_its_open_continuous_physical_read K Kc l
      pair pair₀ pc (sameScaleProductLimit moving scv) univ isOpen_univ (fun _ _=>mem_univ _)
      trueGraphShearBlock trueGraphShearBlockContinuous.continuousOn
    exact E₀ ▸ tr
  have h0c : ContinuousOn h₀ K := by
    rw [←E₀]
    exact trueGraphShearBlockContinuous.comp_continuousOn pc
  have neg : ∀x∈K,(g₀ x).det<0 := fun x hx=>gn (Z₀ x) (interior_subset (visit0 hx))
  have sym : ∀ᶠ n in l,∀x∈K,(gm n x).transpose=gm n x := by
    filter_upwards [sy,inside] with n a b x hx
    exact a (z n x) (interior_subset (b hx))
  obtain ⟨C,p₀,Cn,pp,P⟩ :=
    the_actual_negative_ambient_and_positive_cylindrical_limits_give_one_purely_original_uniform_inverse_and_graph_pressure K Kc l
      gm g₀ s h₀ gcont neg h0c hp moving sym sh
  refine ⟨h0c,sh,C,p₀,Cn,pp,?_⟩
  filter_upwards [inside,P] with n i p
  exact ⟨i,p⟩

#print axioms the_same_actual_fixed_alpha_heights_and_their_true_lorentzian_limit_pay_their_own_induced_pressure_and_inverse
end
end EMClassification.Tod3.C30RSeatFlux
