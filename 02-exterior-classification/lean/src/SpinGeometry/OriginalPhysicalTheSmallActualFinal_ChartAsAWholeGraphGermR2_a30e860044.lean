import C30RSeatSpin.OriginalPhysicalTheSameMovingFixedAlphaFinalGraphSamplesItsOwnUniformOriginalSpacetimeFieldLimitsR2

/-! The old moving angle, not just the fixed-alpha point, remains in the
same genuine launch chart on a neighborhood of every late compact
graph point. Thus the actual material event equality is a germ and
can be differentiated without an independent registered-angle premise. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Y" => (ℝ×ℝ)
local notation "W" => SpaceModel
variable {C : Type*} [TopologicalSpace C] [ChartedSpace Y C]

theorem the_same_true_small_fixed_alpha_height_keeps_its_real_moving_angle_in_its_own_original_chart_as_a_graph_germ
    {I : Type*} (l : Filter I) (K : Set W) (Kc : IsCompact K)
    (i : C) (Φ : C×ℝ→C) (Φc : Continuous Φ) (Φ0 : ∀y,Φ (y,0)=y)
    (v : I→W→ℝ) (vc : TendstoUniformlyOn v (fun _=>0) l K)
    (vs : ∀ᶠ n in l,∀x∈K,ContinuousAt (v n) x)
    (base : ∀x∈K,actualEndFixedAlphaDirection x∈(chartAt Y i).target) :
    ∀ᶠ n in l,∀x∈K,∀ᶠ y in 𝓝 x,
      Φ ((chartAt Y i).symm (actualEndFixedAlphaDirection y),-(actualEndFixedAlphaRadius y*v n y))∈
        (chartAt Y i).source := by
  let χ := chartAt Y i
  let r := actualEndFixedAlphaRadius
  let a := actualEndFixedAlphaDirection
  let P : Set (W×ℝ) := {p | a p.1∈χ.target}
  let M : W×ℝ→C := fun p=>Φ (χ.symm (a p.1),-(r p.1*p.2))
  let O := P∩M ⁻¹' χ.source
  have aC : Continuous (fun p : W×ℝ=>a p.1) := a.continuous.comp continuous_fst
  have Po : IsOpen P := χ.open_target.preimage aC
  have hM : ContinuousOn M P :=
    Φc.comp_continuousOn ((χ.continuousOn_symm.comp aC.continuousOn (fun _ q=>q)).prodMk
      (((r.continuous.comp continuous_fst).mul continuous_snd).neg.continuousOn))
  have Oo : IsOpen O := hM.isOpen_inter_preimage Po χ.open_source
  let u : W→W×ℝ := fun x=>(x,0)
  have uc : ContinuousOn u K := (continuous_id.prodMk continuous_const).continuousOn
  have seed : MapsTo u K O := by
    intro x hx
    refine ⟨base x hx,?_⟩
    change Φ (χ.symm (a x),-(r x*0))∈χ.source
    rw [mul_zero,neg_zero,Φ0]
    exact χ.map_target (base x hx)
  obtain ⟨E,Eu,_,small⟩ := lebesgue_number_of_compact_open (Kc.image_of_continuousOn uc) Oo (MapsTo.image_subset seed)
  have unit : TendstoUniformlyOn (fun _ : I=>(id : W→W)) id l K :=
    fun V hV=>Filter.Eventually.of_forall (fun _ _ _=>refl_mem_uniformity hV)
  have pv : TendstoUniformlyOn (fun n (x:W)=>(x,v n x)) u l K :=
    fun V hV=>tendsto_diag.eventually ((unit.prodMk vc) V hV)
  filter_upwards [pv E Eu,vs] with n near smooth
  intro x hx
  have inside := small (u x) ⟨x,hx,rfl⟩ (near x hx)
  have cont : ContinuousAt (fun y:W=>(y,v n y)) x := continuousAt_id.prodMk (smooth x hx)
  exact (cont.eventually (Oo.eventually_mem inside)).mono (fun _ y=>y.2)

theorem the_real_fixed_alpha_graph_phase_identity_and_small_height_pay_the_genuine_same_angular_event_germ
    {I M : Type*} [TopologicalSpace M] (l : Filter I) (K : Set W) (Kc : IsCompact K)
    (i : C) (Φ : C×ℝ→C) (Φc : Continuous Φ) (Φ0 : ∀y,Φ (y,0)=y)
    (Φadd : ∀y t s,Φ (y,t+s)=Φ (Φ (y,t),s))
    (v : I→W→ℝ) (vc : TendstoUniformlyOn v (fun _=>0) l K)
    (vs : ∀ᶠ n in l,∀x∈K,ContinuousAt (v n) x)
    (base : ∀x∈K,actualEndFixedAlphaDirection x∈(chartAt Y i).target)
    (η : I→W→C) (event : I→W→M) (write : I→SpaceTimeModel→M) (D : I→Set W) :
    (∀ᶠ n in l,∀x∈K,x∈D n) → (∀n,IsOpen (D n)) →
    (∀n y,y∈D n→
      Φ (η n y,actualEndFixedAlphaRadius y*v n y)=
        (chartAt Y i).symm (actualEndFixedAlphaDirection y) ∧
      (η n y∈(chartAt Y i).source→event n y=write n
        (originalChargedNativePhaseVector (v n y,actualEndFixedAlphaRadius y,(chartAt Y i) (η n y))))) →
    ∀ᶠ n in l,∀x∈K,∀ᶠ y in 𝓝 x,
      event n y=write n (originalChargedNativePhaseVector
        (v n y,actualEndFixedAlphaRadius y,(chartAt Y i) (η n y))) ∧
      Φ (η n y,actualEndFixedAlphaRadius y*v n y)=(chartAt Y i).symm (actualEndFixedAlphaDirection y) := by
  intro dK dO literal
  have mov := the_same_true_small_fixed_alpha_height_keeps_its_real_moving_angle_in_its_own_original_chart_as_a_graph_germ
    l K Kc i Φ Φc Φ0 v vc vs base
  filter_upwards [mov,dK] with n hs hd
  intro x hx
  filter_upwards [hs x hx,(dO n).eventually_mem (hd x hx)] with y orig mem
  obtain ⟨a,e⟩ := literal n y mem
  have b : Φ ((chartAt Y i).symm (actualEndFixedAlphaDirection y),-(actualEndFixedAlphaRadius y*v n y))=η n y := by
    rw [←a,←Φadd,add_neg_cancel,Φ0]
  rw [b] at orig
  exact ⟨e orig,a⟩

#print axioms the_same_true_small_fixed_alpha_height_keeps_its_real_moving_angle_in_its_own_original_chart_as_a_graph_germ
#print axioms the_real_fixed_alpha_graph_phase_identity_and_small_height_pay_the_genuine_same_angular_event_germ

end
end EMClassification.Tod3.C30RSeatFlux
