import DOC_ACTUAL_TAIL_QUOTIENT_OPEN_R2
import DOC_ACTUAL_FIXED_END_COMPACT_BRACKET_R2
import Mathlib.Topology.Maps.Proper.Basic

open Set
open scoped Manifold Topology
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFixedEndSphere_compact
    (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ} (hR : H.R < R) :
    let K : Set SpaceModel := {u | ‖u‖ = R}
    let A : Set H.outside := Subtype.val ⁻¹' (H.selectedEnd.ι '' K)
    IsCompact A ∧ A ⊆ H.cutInExterior := by
  let K : Set SpaceModel := {u | ‖u‖ = R}
  let A : Set H.outside := Subtype.val ⁻¹' (H.selectedEnd.ι '' K)
  have hKc : IsClosed K := isClosed_eq continuous_norm continuous_const
  have hKB : K ⊆ Metric.closedBall (0:SpaceModel) R := by
    intro u hu
    change ‖u‖ = R at hu
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right,hu] using (le_refl R))
  have hK : IsCompact K := (isCompact_closedBall (0:SpaceModel) R).of_isClosed_subset hKc hKB
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfar (u : K) : H.R < ‖u.val‖ := by
    have hu : ‖u.val‖ = R := u.property
    rw [hu]
    exact hR
  let f : K → H.outside := fun u => (H.actualTailCut (⟨u.val,hfar u⟩ : H.FarLabel)).val
  have hf (u : K) : (f u).val = H.selectedEnd.ι u.val := H.actualTailCut_val ⟨u.val,hfar u⟩
  have hι : Continuous (fun u : K => H.selectedEnd.ι u.val) :=
    H.selectedEnd.smooth.continuousOn.comp_continuous continuous_subtype_val
      (fun u => H.beyond_original_radius.trans (hfar u))
  have hf0 : Continuous f := by
    apply continuous_induced_rng.mpr
    have he : (Subtype.val ∘ f) = fun u : K => H.selectedEnd.ι u.val := funext hf
    exact he.symm ▸ hι
  have hr : range f = A := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,(hf u).symm⟩
    · rintro ⟨u,hu,he⟩
      refine ⟨⟨u,hu⟩,Subtype.ext ?_⟩
      exact (hf ⟨u,hu⟩).trans he
  change IsCompact A ∧ A ⊆ H.cutInExterior
  refine ⟨?_,?_⟩
  · rw [←hr]
    exact isCompact_range hf0
  · intro x hx
    change x ∈ A at hx
    rw [←hr] at hx
    obtain ⟨u,rfl⟩ := hx
    exact (H.actualTailCut (⟨u.val,hfar u⟩ : H.FarLabel)).property

theorem ClassificationInput.actualStationaryTube_closed_of_local_times
    (H : ClassificationInput (M:=M) (S:=S)) (A : Set H.outside) (hA : IsClosed A) :
    let φ := stationaryRestriction H.flow H.outside H.outside_stationary
    let T : Set H.outside := {x | ∃ t : ℝ, ∃ y ∈ A, φ t y = x}
    (∀ p ∈ closure T, ∃ U : Set H.outside, IsOpen U ∧ p ∈ U ∧
      ∃ a b : ℝ, ∀ x ∈ T ∩ U, ∃ t ∈ Icc a b, ∃ y ∈ A, φ t y = x) → IsClosed T := by
  dsimp only
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let T : Set H.outside := {x | ∃ t : ℝ, ∃ y ∈ A, φ t y = x}
  intro hlocal
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨U,hU,hpU,a,b,hbr⟩ := hlocal p hp
  let J : Icc a b × H.outside → H.outside := fun q => φ (-q.1.val) q.2
  let C : Set (Icc a b × H.outside) := J ⁻¹' A
  have hJ : Continuous J :=
    (continuous_snd.comp H.actualOrbitActionMap_continuous).comp
      ((continuous_neg.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have hC : IsClosed C := hA.preimage hJ
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp
    (isCompact_Icc : IsCompact (Icc a b))
  have hproj : IsClosed ((Prod.snd : Icc a b × H.outside → H.outside) '' C) :=
    (isClosedMap_snd_of_compactSpace :
      IsClosedMap (Prod.snd : Icc a b × H.outside → H.outside)) C hC
  have hleft (t : ℝ) (x : H.outside) : φ (-t) (φ t x) = x := by
    apply Subtype.ext
    change H.flow.eval (-t) (H.flow.eval t x.val) = x.val
    rw [← H.flow.add,neg_add_cancel,H.flow.zero]
  have hright (t : ℝ) (x : H.outside) : φ t (φ (-t) x) = x := by
    apply Subtype.ext
    change H.flow.eval t (H.flow.eval (-t) x.val) = x.val
    rw [← H.flow.add,add_neg_cancel,H.flow.zero]
  have hsub : T ∩ U ⊆ (Prod.snd : Icc a b × H.outside → H.outside) '' C := by
    intro x hx
    obtain ⟨t,ht,y,hy,heq⟩ := hbr x hx
    refine ⟨(⟨t,ht⟩,x),?_,rfl⟩
    change φ (-t) x ∈ A
    rw [←heq,hleft]
    exact hy
  have hp' : p ∈ closure (T ∩ U) := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨q,hq,hqT⟩ := mem_closure_iff_nhds.mp hp (V ∩ U)
      (Filter.inter_mem hV (hU.mem_nhds hpU))
    exact ⟨q,hq.1,hqT,hq.2⟩
  obtain ⟨⟨t,x⟩,ht,rfl⟩ := closure_minimal hsub hproj hp'
  exact ⟨t.val,φ (-t.val) x,ht,hright t.val x⟩

theorem ClassificationInput.actualStationaryTube_closed_of_fixedEndBracket
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖)
    (A : Set H.outside) (hA : IsClosed A) (hAcut : A ⊆ H.cutInExterior) :
    IsClosed {z : H.outside | ∃ t : ℝ, ∃ y ∈ A,
      stationaryRestriction H.flow H.outside H.outside_stationary t y = z} := by
  apply H.actualStationaryTube_closed_of_local_times A hA
  intro p _
  obtain ⟨a,b,hbr⟩ := H.actualFixedEndCompactBracket x hx {p} isCompact_singleton
  let U : Set H.outside := {q | Chronological H.g H.timeDirection
      (H.flow.eval a (H.selectedEnd.ι x)) q.val ∧
      Chronological H.g H.timeDirection q.val (H.flow.eval b (H.selectedEnd.ι x))}
  have hU : IsOpen U :=
    ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction _).preimage continuous_subtype_val).inter
    ((chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction _).preimage continuous_subtype_val)
  refine ⟨U,hU,hbr p (by simp),a,b,?_⟩
  intro z hz
  obtain ⟨t,y,hy,he⟩ := hz.1
  have hback : H.flow.eval (-t) z.val = y.val := by
    have hv : H.flow.eval t y.val = z.val := congrArg (fun q : H.outside => q.val) he
    rw [←hv,←H.flow.add,neg_add_cancel,H.flow.zero]
  have htb := H.actualCutOrbitShiftBound x hx (hAcut hy) hz.2.1 hz.2.2 hback
  exact ⟨t,⟨by linarith [htb.2],by linarith [htb.1]⟩,y,hy,he⟩

theorem ClassificationInput.actualFixedEndCylinder_closed
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (hx : H.R < ‖x‖)
    {R : ℝ} (hR : H.R < R) :
    IsClosed {z : H.outside | ∃ t : ℝ,
      ∃ y ∈ (Subtype.val ⁻¹' (H.selectedEnd.ι '' {u : SpaceModel | ‖u‖ = R}) : Set H.outside),
      stationaryRestriction H.flow H.outside H.outside_stationary t y = z} := by
  let _ : T2Space M := H.hausdorff
  obtain ⟨hK,hcut⟩ := H.actualFixedEndSphere_compact hR
  exact H.actualStationaryTube_closed_of_fixedEndBracket x hx _ hK.isClosed hcut

end EMClassification

#print axioms EMClassification.ClassificationInput.actualFixedEndSphere_compact
#print axioms EMClassification.ClassificationInput.actualStationaryTube_closed_of_local_times
#print axioms EMClassification.ClassificationInput.actualStationaryTube_closed_of_fixedEndBracket
#print axioms EMClassification.ClassificationInput.actualFixedEndCylinder_closed
