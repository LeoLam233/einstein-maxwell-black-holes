import Mathlib.Topology.Constructions
import C30RTod5OneGenuinePositiveAngularDensityAndItsActualPublishedFlowDefineOneExactGlobalLogCorotatingChangeOfCoordinates

namespace EMClassification.Tod4
open Set Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The original logarithmic collar is re-written, not extended. Each
sufficiently late co-rotating cut lies inside the same original collar.
The closed deep set is a closed condition on one closed deep old set,
so this does not mistake relative closedness for closedness in Q. -/
theorem c30rTod5_the_same_true_degenerate_orbit_collar_owns_its_cofinal_density_depth_and_its_original_closed_deep_tails
    {Q C:Type*}[TopologicalSpace Q][TopologicalSpace C][CompactSpace C]
    (e:OpenPartialHomeomorph Q (ℝ×C))(d:ℝ)
    (et:e.target=Ioi d×ˢ(univ:Set C))
    (closed:∀s>d,IsClosed (e.symm '' (Ici s×ˢ(univ:Set C))))
    (Γ:C→ℝ)(gc:Continuous Γ)(gp:∀y,0<Γ y)
    (P:ℝ→C→C)(ps:Continuous (fun z:ℝ×C=>P z.1 z.2))
    (zero:∀y,P 0 y=y)(add:∀s t y,P (s+t) y=P s (P t y))(inv:∀s y,Γ (P s y)=Γ y):
    ∃ B≥0,(∀y,|Real.log (Γ y)|≤B) ∧ ∀ L>d+B,∃ k:OpenPartialHomeomorph Q (ℝ×C),
      k.target=Ioi L×ˢ(univ:Set C) ∧
      k.source⊆e.source ∧
      (∀b y,k.symm (b,y)=e.symm (b-Real.log (Γ y),P b y)) ∧
      (∀q∈k.source,k q=((e q).1+Real.log (Γ (e q).2),P (-((e q).1+Real.log (Γ (e q).2))) (e q).2)) ∧
      (∀s>L,IsClosed (k.symm '' (Ici s×ˢ(univ:Set C))) ∧ IsOpen (k.symm '' (Ioi s×ˢ(univ:Set C)))) ∧
      ∀s>L,
        e.symm '' (Ioi (s+B)×ˢ(univ:Set C)) ⊆ k.symm '' (Ioi s×ˢ(univ:Set C)) ∧
        k.symm '' (Ioi s×ˢ(univ:Set C)) ⊆ e.symm '' (Ioi (s-B)×ˢ(univ:Set C)) := by
  classical
  let g:=Real.log∘Γ
  have gC:Continuous g:=gc.log (fun y=>(gp y).ne')
  obtain ⟨B₀,hB₀⟩:=(isCompact_univ (X:=C)).exists_bound_of_continuousOn gC.continuousOn
  let B:=max 0 B₀
  have bd(y:C):|g y|≤B:=
    ((by simpa only [Real.norm_eq_abs] using hB₀ y (mem_univ y) : |g y|≤B₀)).trans (le_max_right _ _)
  let F:=c30rTod5ActualDegenerateLogCorotatingHomeomorph Γ gc gp P ps zero add inv
  have Ff(z:ℝ×C):F z=(z.1+g z.2,P (-(z.1+g z.2)) z.2):=rfl
  have Fi(z:ℝ×C):F.symm z=(z.1-g z.2,P z.1 z.2):=rfl
  let depth:Q→ℝ:=fun q=>(e q).1+g (e q).2
  refine ⟨B,le_max_left _ _,bd,?_⟩
  intro L LX
  let U:=Ioi L×ˢ(univ:Set C)
  have Uo:IsOpen U:=isOpen_Ioi.prod isOpen_univ
  let E:=e.trans F.toOpenPartialHomeomorph
  let k:=E.trans (OpenPartialHomeomorph.ofSet U Uo)
  have late(z:ℝ×C)(Z:z∈U):F.symm z∈e.target:=by
    rw [Fi,et]
    have h: L<z.1:=Z.1
    have b: g z.2≤B:=(abs_le.mp (bd z.2)).2
    exact ⟨show d<z.1-g z.2 by linarith only [h,b,LX],mem_univ _⟩
  have EU:U⊆E.target:=by
    intro z Z
    change z∈(e.trans F.toOpenPartialHomeomorph).target
    rw [OpenPartialHomeomorph.trans_target]
    exact ⟨mem_univ _,late z Z⟩
  have kt:k.target=U:=by
    change (E.trans (OpenPartialHomeomorph.ofSet U Uo)).target=U
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_self_of_subset_left EU
  have ks:k.source⊆e.source:=fun _ h=>h.1.1
  have ki(b:ℝ)(y:C):k.symm (b,y)=e.symm (b-g y,P b y):=rfl
  have kf(q:Q):k q=(depth q,P (-(depth q)) (e q).2):=rfl
  refine ⟨k,kt,ks,ki,fun q _=>kf q,?_,?_⟩
  · intro s SL
    let V:=e.symm '' (Ici (s-B)×ˢ(univ:Set C))
    have ds:d<s-B:=by linarith only [SL,LX]
    have vc:IsClosed V:=closed _ ds
    have vt:V⊆e.source:=by
      rintro q ⟨z,Z,rfl⟩
      exact e.map_target (by rw [et]; exact ⟨lt_of_lt_of_le ds Z.1,mem_univ _⟩)
    have dC:ContinuousOn depth V:=
      (continuous_fst.continuousOn.add (gC.comp continuous_snd).continuousOn).comp (e.continuousOn.mono vt) (fun _ _=>mem_univ _)
    have same:k.symm '' (Ici s×ˢ(univ:Set C))=V∩depth⁻¹' (Ici s):=by
      ext q
      constructor
      · rintro ⟨z,Z,rfl⟩
        have X:z∈U:=⟨SL.trans_le Z.1,mem_univ _⟩
        have Y:F.symm z∈e.target:=late z X
        have fr:e (k.symm z)=F.symm z:=by
          change e (e.symm (F.symm z))=F.symm z
          exact e.right_inv Y
        have bz:g z.2≤B:=(abs_le.mp (bd z.2)).2
        refine ⟨⟨F.symm z,?_,rfl⟩,?_⟩
        · rw [Fi]
          have dz:s≤z.1:=Z.1
          exact ⟨show s-B≤z.1-g z.2 by linarith only [bz,dz],mem_univ _⟩
        · change s≤(F (e (k.symm z))).1
          rw [fr,F.apply_symm_apply]
          exact Z.1
      · rintro ⟨W,H⟩
        let z:=F (e q)
        have T:z∈Ici s×ˢ(univ:Set C):=⟨H,mem_univ _⟩
        have eq:k.symm z=q:=by
          change e.symm (F.symm (F (e q)))=q
          rw [F.symm_apply_apply,e.left_inv (vt W)]
        exact ⟨z,T,eq⟩
    refine ⟨?_,?_⟩
    · rw [same]
      let S₀:Set V:=(fun x:V=>depth x.val)⁻¹' Ici s
      have dr:Continuous (fun x:V=>depth x.val):=continuousOn_iff_continuous_restrict.mp dC
      have sc:IsClosed S₀:=isClosed_Ici.preimage dr
      have image:(Subtype.val:V→Q) '' S₀=V∩depth⁻¹' Ici s:=by
        ext x
        constructor
        · rintro ⟨y,Y,rfl⟩
          exact ⟨y.property,Y⟩
        · rintro ⟨X,Y⟩
          exact ⟨⟨x,X⟩,Y,rfl⟩
      rw [←image]
      exact vc.isClosedMap_subtype_val _ sc
    · have oo:IsOpen (Ioi s×ˢ(univ:Set C)):=isOpen_Ioi.prod isOpen_univ
      have sub:(Ioi s×ˢ(univ:Set C))⊆k.target:=by rw [kt]; exact fun _ X=>⟨SL.trans X.1,mem_univ _⟩
      exact k.symm.isOpen_image_of_subset_source oo sub
  · intro s SL
    constructor
    · rintro q ⟨z,Z,rfl⟩
      have zt:z∈e.target:=by
        rw [et]
        have h:s+B<z.1:=Z.1
        exact ⟨show d<z.1 by linarith only [SL,LX,h,show 0≤B from le_max_left _ _],mem_univ _⟩
      have low:-B≤g z.2:=(abs_le.mp (bd z.2)).1
      have dz:s+B<z.1:=Z.1
      have hz:s<z.1+g z.2:=by linarith only [dz,low]
      refine ⟨F z,?_,?_⟩
      · rw [Ff];exact ⟨hz,mem_univ _⟩
      · change e.symm (F.symm (F z))=e.symm z
        rw [F.symm_apply_apply]
    · rintro q ⟨z,Z,rfl⟩
      have b:g z.2≤B:=(abs_le.mp (bd z.2)).2
      refine ⟨F.symm z,?_,rfl⟩
      rw [Fi]
      have dz:s<z.1:=Z.1
      exact ⟨show s-B<z.1-g z.2 by linarith only [dz,b],mem_univ _⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_degenerate_orbit_collar_owns_its_cofinal_density_depth_and_its_original_closed_deep_tails