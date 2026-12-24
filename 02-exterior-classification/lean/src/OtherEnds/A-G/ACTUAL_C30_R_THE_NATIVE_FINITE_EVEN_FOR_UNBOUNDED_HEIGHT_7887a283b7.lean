import DOC_ACTUAL_FLOWBOX_GLOBAL_AFFINE_TIME_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- C30R (2421--2433): the reference and actual cut have exactly the same
image on each radius.  The inverse angular representative lies on the original
angular orbit; no injectivity, angular derivatives, or bound uniform in radius
is needed.  The full radial homotopy is proper as well. -/
theorem ClassificationInput.other_end_actual_unbounded_stationary_graph_reaches_every_angle_on_its_own_orbit_and_has_the_same_physical_quotient_at_every_radius
    (H : ClassificationInput (M:=M) (S:=S))
    {R C : Type*} [TopologicalSpace R] [T2Space R] [TopologicalSpace C] [T2Space C] [CompactSpace C]
    (P : StationaryFlow C) (pc : Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
    (i : R×C→H.actualOutsideOpen) (h : R×C→ℝ) (hc : Continuous h) :
    let A : R×C→R×C := fun z=>(z.1,P.eval (-(h z)) z.2)
    let K : Icc (0:ℝ) 1 × (R×C)→R×C := fun q=>(q.2.1,P.eval (-(q.1.val*h q.2)) q.2.2)
    let b : R×C→OrbitSpace H.flow H.outside := fun z=>H.actualOrbitProjection (i z)
    let G : R×C→H.actualOutsideOpen := fun z=>
      restrictedOrbitFlow H.flow H.outside (fun a _ hy=>H.outside_stationary a hy) (h z) (i (A z))
    (∀ r:R,∃ B:ℝ,0≤B ∧ ∀ y:C,∃ s∈Icc (-B) B,s=h (r,P.eval s y) ∧ A (r,P.eval s y)=(r,y)) ∧
    Surjective A ∧ Continuous K ∧
    (∀ Z:Set (R×C),IsCompact Z→IsCompact (K ⁻¹' Z)) ∧
    (∀ z:R×C,H.actualOrbitProjection (G z)=b (A z)) ∧
    (∀ r:R,range (fun y:C=>H.actualOrbitProjection (G (r,y)))=range (fun y:C=>b (r,y))) ∧
    (∀ (L:Filter R) (Z:Set (OrbitSpace H.flow H.outside)),
      (∀ᶠ r in L,∀ y:C,H.actualOrbitProjection (G (r,y))∉Z) ↔
        (∀ᶠ r in L,∀ y:C,b (r,y)∉Z)) := by
  classical
  intro A K b G
  have hit (r:R) : ∃B:ℝ,0≤B ∧ ∀y:C,∃s∈Icc (-B) B,
      s=h (r,P.eval s y) ∧ A (r,P.eval s y)=(r,y) := by
    have ch : Continuous (fun y:C=>h (r,y)) := hc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨b,ub⟩ := (isCompact_univ (X:=C)).bddAbove_image ch.abs.continuousOn
    let B := max b 0
    have hB : 0≤B := le_max_right _ _
    have bd (y:C) : -B≤h (r,y) ∧ h (r,y)≤B :=
      abs_le.mp ((ub ⟨y,mem_univ _,rfl⟩).trans (le_max_left _ _))
    refine ⟨B,hB,?_⟩
    intro y
    let g : ℝ→ℝ := fun s=>s-h (r,P.eval s y)
    have cg : Continuous g := continuous_id.sub (ch.comp (pc.comp (continuous_id.prodMk continuous_const)))
    have mid : (0:ℝ)∈Icc (g (-B)) (g B) :=
      ⟨sub_nonpos.mpr (bd (P.eval (-B) y)).1,sub_nonneg.mpr (bd (P.eval B y)).2⟩
    obtain ⟨s,hs,z⟩ := intermediate_value_Icc (show -B≤B by linarith) cg.continuousOn mid
    have fixed : s=h (r,P.eval s y) := sub_eq_zero.mp z
    refine ⟨s,hs,fixed,?_⟩
    change (r,P.eval (-(h (r,P.eval s y))) (P.eval s y))=(r,y)
    rw [←fixed,←P.add,neg_add_cancel,P.zero]
  have onto (r:R) (y:C) : ∃ x:C,A (r,x)=(r,y) := by
    obtain ⟨B,_,reach⟩ := hit r
    obtain ⟨s,_,_,e⟩ := reach y
    exact ⟨P.eval s y,e⟩
  have kc : Continuous K := by
    have t : Continuous (fun q:Icc (0:ℝ) 1 × (R×C)=> -(q.1.val*h q.2)) :=
      ((continuous_subtype_val.comp continuous_fst).mul (hc.comp continuous_snd)).neg
    exact (continuous_fst.comp continuous_snd).prodMk
      (pc.comp (t.prodMk (continuous_snd.comp continuous_snd)))
  have proper (Z:Set (R×C)) (cz:IsCompact Z) : IsCompact (K ⁻¹' Z) := by
    have compact := (isCompact_univ (X:=Icc (0:ℝ) 1)).prod
      ((cz.image (continuous_fst : Continuous (Prod.fst : R×C→R))).prod (isCompact_univ (X:=C)))
    apply compact.of_isClosed_subset (cz.isClosed.preimage kc)
    intro z hz
    exact ⟨mem_univ _,⟨K z,hz,rfl⟩,mem_univ _⟩
  have read (z:R×C) : H.actualOrbitProjection (G z)=b (A z) :=
    (Quotient.sound (show (orbitSetoid H.flow H.outside).r (i (A z)) (G z) from ⟨h z,rfl⟩)).symm
  have same (r:R) : range (fun y:C=>H.actualOrbitProjection (G (r,y)))=range (fun y:C=>b (r,y)) := by
    apply Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      exact ⟨P.eval (-(h (r,y))) y,(read (r,y)).symm⟩
    · rintro _ ⟨y,rfl⟩
      obtain ⟨x,eq⟩ := onto r y
      exact ⟨x,(read (r,x)).trans (congrArg b eq)⟩
  refine ⟨hit,?_,kc,proper,read,same,?_⟩
  · rintro ⟨r,y⟩; obtain ⟨x,hx⟩ := onto r y; exact ⟨(r,x),hx⟩
  · intro L Z
    constructor
    · intro e
      filter_upwards [e] with r avoid
      intro y
      obtain ⟨x,ex⟩ := onto r y
      have eq := (read (r,x)).trans (congrArg b ex)
      exact eq ▸ avoid x
    · intro e
      filter_upwards [e] with r avoid
      intro y;rw [read];exact avoid (P.eval (-(h (r,y))) y)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_unbounded_stationary_graph_reaches_every_angle_on_its_own_orbit_and_has_the_same_physical_quotient_at_every_radius
