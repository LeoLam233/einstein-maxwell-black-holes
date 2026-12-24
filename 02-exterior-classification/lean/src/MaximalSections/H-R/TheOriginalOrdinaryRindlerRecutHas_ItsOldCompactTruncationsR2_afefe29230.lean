import C30RTod5TheSamePositiveGravityLogarithmRebasesToItsActualRindlerRadiusAndZeroTimeAngleWithoutMovingAnyEndCut

namespace EMClassification.Tod4
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem c30rTod5_the_actual_ordinary_positive_surface_gravity_clock_zero_rebase_keeps_the_same_orbit_chart_and_its_exact_closed_and_open_rindler_cuts
    {Q C V E VQ EQ:Type*}[TopologicalSpace Q][TopologicalSpace C]
    [NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace V][ChartedSpace V C]
    [NormedAddCommGroup EQ][NormedSpace ℝ EQ][TopologicalSpace VQ][ChartedSpace VQ Q]
    (I:ModelWithCorners ℝ E V)(IQ:ModelWithCorners ℝ EQ VQ)[IsManifold I ∞ C][IsManifold IQ ∞ Q]
    (e:OpenPartialHomeomorph Q (ℝ×C))(l κ:ℝ)(P:ℝ→C→C)
    (ps:ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z:ℝ×C=>P z.1 z.2))
    (p₀:∀y,P 0 y=y)(pa:∀s t y,P (s+t) y=P s (P t y))
    (target:e.target=Ioi l×ˢ(univ:Set C))
    (closed:∀s>l,IsClosed (e.symm '' (Ici s×ˢ(univ:Set C))))
    (es:ContMDiffOn IQ (𝓘(ℝ,ℝ).prod I) ∞ e e.source)
    (ei:ContMDiffOn (𝓘(ℝ,ℝ).prod I) IQ ∞ e.symm e.target) :
    let a:=Real.log (κ/2)
    let F:=c30rTod5ActualRindlerClockZeroRebase κ P ps.continuous p₀ pa
    let q:=e.trans F.toOpenPartialHomeomorph
    q.source=e.source ∧ q.target=Ioi ((l+a)/2)×ˢ(univ:Set C) ∧
    ContMDiffOn IQ (𝓘(ℝ,ℝ).prod I) ∞ q q.source ∧
    ContMDiffOn (𝓘(ℝ,ℝ).prod I) IQ ∞ q.symm q.target ∧
    (∀b y,q.symm (b,y)=e.symm (2*b-a,P ((2*b-a)/(2*κ)) y)) ∧
      ∀b>((l+a)/2),
        q.symm '' (Ici b×ˢ(univ:Set C))=e.symm '' (Ici (2*b-a)×ˢ(univ:Set C)) ∧
        q.symm '' (Ioi b×ˢ(univ:Set C))=e.symm '' (Ioi (2*b-a)×ˢ(univ:Set C)) ∧
        IsClosed (q.symm '' (Ici b×ˢ(univ:Set C))) ∧ IsOpen (q.symm '' (Ioi b×ˢ(univ:Set C))) := by
  intro a F q
  have src:q.source=e.source:=by simp [q]
  have f(b:ℝ)(y:C):F.symm (b,y)=(2*b-a,P ((2*b-a)/(2*κ)) y):=rfl
  have tar:q.target=Ioi ((l+a)/2)×ˢ(univ:Set C):=by
    ext z
    obtain ⟨b,y⟩:=z
    change (b,y)∈(e.trans F.toOpenPartialHomeomorph).target ↔ _
    rw [OpenPartialHomeomorph.trans_target]
    change ((b,y)∈univ ∧ F.symm (b,y)∈e.target) ↔ _
    rw [f,target]
    simp only [mem_univ,true_and,mem_prod,mem_Ioi,and_true]
    constructor <;>intro h <;>linarith only [h]
  have maps:MapsTo F.symm q.target e.target:=by
    rintro ⟨b,y⟩ by'
    rw [tar] at by'
    have h: (l+a)/2<b:=by simpa using by'
    rw [f,target]
    refine ⟨?_,mem_univ _⟩
    change l<2*b-a
    linarith only [h]
  obtain ⟨fs,fi⟩:=c30rTod5_the_same_positive_gravity_zero_clock_angular_rebase_is_smooth_with_its_exact_inverse
    I κ P ps p₀ pa
  obtain ⟨qs,qi⟩:=c30rTod5_the_same_physical_zero_clock_end_chart_is_smooth_in_both_directions_as_a_true_original_orbit_chart
    I IQ e q F es ei fs fi (le_of_eq src) maps (fun _ _=>rfl) (fun _ _=>rfl)
  refine ⟨src,tar,qs,qi,fun _ _=>rfl,?_⟩
  intro b late
  have bh:l<2*b-a:=by linarith only [late]
  have eq (B:Set ℝ):q.symm '' (B×ˢ(univ:Set C))=e.symm '' (F.symm '' (B×ˢ(univ:Set C))):=by
    rw [Set.image_image];rfl
  have image(B A:Set ℝ)(read:∀s:ℝ,s∈B↔2*s-a∈A):
      F.symm '' (B×ˢ(univ:Set C))=A×ˢ(univ:Set C):=by
    ext z
    obtain ⟨s,y⟩:=z
    constructor
    · rintro ⟨⟨b,y'⟩,bB,h⟩
      rw [←h,f]
      exact ⟨(read b).mp bB.1,mem_univ _⟩
    · intro h
      have w:(s+a)/2∈B:=(read _).mpr (by convert h.1 using 1 <;> ring)
      have ff:F (s,y)=((s+a)/2,P (-(s/(2*κ))) y):=rfl
      refine ⟨F (s,y),?_,F.symm_apply_apply _⟩
      rw [ff]
      exact ⟨w,mem_univ _⟩
  have ci:=image (Ici b) (Ici (2*b-a)) (fun s=>by
    change (b≤s)↔(2*b-a≤2*s-a)
    constructor <;>intro h <;>linarith only [h])
  have oi:=image (Ioi b) (Ioi (2*b-a)) (fun s=>by
    change (b<s)↔(2*b-a<2*s-a)
    constructor <;>intro h <;>linarith only [h])
  have h₀: q.symm '' (Ici b×ˢ(univ:Set C))=e.symm '' (Ici (2*b-a)×ˢ(univ:Set C)):=by rw [eq,ci]
  have h₁: q.symm '' (Ioi b×ˢ(univ:Set C))=e.symm '' (Ioi (2*b-a)×ˢ(univ:Set C)):=by rw [eq,oi]
  refine ⟨h₀,h₁,h₀.symm ▸ closed _ bh,?_⟩
  apply q.symm.isOpen_image_of_subset_source (isOpen_Ioi.prod isOpen_univ)
  rintro ⟨z,y⟩ hy
  change (z,y)∈q.target
  rw [tar]
  exact ⟨late.trans hy.1,mem_univ _⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_ordinary_positive_surface_gravity_clock_zero_rebase_keeps_the_same_orbit_chart_and_its_exact_closed_and_open_rindler_cuts
