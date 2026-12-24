import integration_tod3.SpinActualTheSameLocalPhysicalMaxwellRepresentativesBuildAFiniteFixedInwardRoomFamilyOverTheTrueCompactSeamBand

/-! If the actual physical double has no finite face, its two whole
open halves already provide the selection needed in the reflected
weak identity. The signed cutoff is a locally constant height on
the same double, not the physical height of any end. The compact
inward test band is genuinely empty, and no Maxwell field is copied. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem the_same_original_physical_double_with_no_finite_face_has_its_signed_height_and_all_empty_inward_band_inputs_without_a_new_field
    {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) (U : Set M) (Uo : IsOpen U) [Nonempty U]
    (ρ : M ≃ₜ M) (s₀ : M→ℝ) (s0c : Continuous s₀) (up : U={x | 0<s₀ x})
    (reflects : ∀x,s₀ (ρ x)= -s₀ x) (noFace : ∀x,s₀ x≠0)
    (t : M→ℝ) (E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)) :
    ∃ (s : M→ℝ) (ι : PEmpty×ℝ→M),
      Continuous s ∧ restActualSpatialWrittenSmooth A s ∧ U={x | 0<s x} ∧
      (∀x,s (ρ x)= -s x) ∧ {x | s x=0}=∅ ∧
      (∀x∈U,s x≤2→∃a:PEmpty,ι (a,s x)=x) ∧
      (∀a:PEmpty,ρ (ι (a,0))=ι (a,0)) ∧
      ContinuousOn ι ((univ : Set PEmpty) ×ˢ Icc (0:ℝ) 2) ∧
      (∀a:PEmpty,∀r∈Icc (0:ℝ) 2,s (ι (a,r))=r) ∧
      ∃ seeds : ∀ p : (ι '' ((univ : Set PEmpty) ×ˢ Icc (0:ℝ) 2)),
          ActualFixedOriginalPhysicalInwardRoomSeed A U Uo t E Z p.val,
        (∀p : (ι '' ((univ : Set PEmpty) ×ˢ Icc (0:ℝ) 2)),p.val∉U→t p.val=0 ∧
          (seeds p).t₀ (A.chart p.val p.val)=t p.val ∧
          (fderiv ℝ (s ∘ (A.chart p.val).symm) (A.chart p.val p.val))
            (WithLp.toLp 2 ((seeds p).Z₀ (A.chart p.val p.val)))=0) ∧
        (∀q∈((univ : Set PEmpty) ×ˢ Icc (0:ℝ) 2),let p:=ι q
          ∃ (O : Set (PEmpty×ℝ)) (k : PEmpty×ℝ→SpaceModel),IsOpen O ∧ q∈O ∧
            ContinuousOn (A.chart p ∘ ι) O ∧ ContinuousOn k O ∧
            ∀ z∈O,z.2∈Ioo (0:ℝ) 2→ι z∈(A.chart p).source ∧
              HasDerivAt (fun r=>A.chart p (ι (z.1,r))) (k z) z.2) := by
  let s : M→ℝ := fun x=>if 0<s₀ x then 3 else -3
  let ι : PEmpty×ℝ→M := fun a=>a.1.elim
  have localConstant (x : M) : s=ᶠ[𝓝 x](fun _=>s x) := by
    by_cases p:0<s₀ x
    · have near : ∀ᶠ y in 𝓝 x,0<s₀ y := s0c.continuousAt (Ioi_mem_nhds p)
      filter_upwards [near] with y hy
      simp only [s,p,hy,ite_true]
    · have n : s₀ x<0 := lt_of_le_of_ne (le_of_not_gt p) (noFace x)
      have near : ∀ᶠ y in 𝓝 x,s₀ y<0 := s0c.continuousAt (Iio_mem_nhds n)
      filter_upwards [near] with y hy
      simp only [s,p,not_lt_of_ge hy.le,ite_false]
  have sc : Continuous s := continuous_iff_continuousAt.mpr
    (fun x=>continuousAt_const.congr (localConstant x).symm)
  have ss : restActualSpatialWrittenSmooth A s := by
    intro p y hy
    let d := (A.chart p).symm
    have dc : ContinuousAt d y :=
      (A.chart p).continuousOn_symm.continuousAt ((A.chart p).open_target.mem_nhds hy)
    have L : (s ∘ d)=ᶠ[𝓝 y](fun _=>s (d y)) := dc (localConstant (d y))
    have C : ContDiffAt ℝ ∞ (fun _ : SpaceModel=>s (d y)) y := contDiffAt_const
    exact (C.congr_of_eventuallyEq L).contDiffWithinAt
  have side : U={x | 0<s x} := by
    rw [up]
    ext x
    change (0<s₀ x) ↔ (0<s x)
    by_cases h:0<s₀ x <;> simp [s,h]
  have flip (x : M) : s (ρ x)= -s x := by
    by_cases h:0<s₀ x
    · have k : ¬ 0<s₀ (ρ x) := by rw [reflects]; linarith only [h]
      simp [s,h,k]
    · have n : s₀ x<0 := lt_of_le_of_ne (le_of_not_gt h) (noFace x)
      have k : 0<s₀ (ρ x) := by rw [reflects]; exact neg_pos.mpr n
      simp [s,h,k]
  have none : {x | s x=0}=∅ := by
    ext x
    by_cases h:0<s₀ x <;> simp [s,h]
  have band : ((univ : Set PEmpty) ×ˢ Icc (0:ℝ) 2)=∅ := by
    ext q
    exact q.1.elim
  have noBand (x : (ι '' ((univ : Set PEmpty) ×ˢ Icc (0:ℝ) 2))) : False := by
    obtain ⟨q,_,_⟩ := x.property
    exact q.1.elim
  refine ⟨s,ι,sc,ss,side,flip,none,?_,(fun a=>a.elim),?_ ,(fun a=>a.elim),?_⟩
  · intro x hx h
    have q : 0<s₀ x := by rw [up] at hx; exact hx
    have v : s x=3 := by simp [s,q]
    rw [v] at h
    norm_num at h
  · rw [band]
    exact continuousOn_empty _ 
  · exact ⟨fun x=>(noBand x).elim,fun x=>(noBand x).elim,fun x=>x.1.elim⟩

#print axioms the_same_original_physical_double_with_no_finite_face_has_its_signed_height_and_all_empty_inward_band_inputs_without_a_new_field
end
end EMClassification.Tod3.SwitchedFlux
