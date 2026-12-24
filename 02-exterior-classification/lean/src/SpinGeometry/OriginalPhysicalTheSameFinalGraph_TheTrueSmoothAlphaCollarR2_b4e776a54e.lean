
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedDegenerateOrbitProductGivesTheTrueScaledCartesianCylinderOnEveryActualAngularRoomR3

/-! On the same physical section, the graph angle α of C30R §7.4
is not the angle of the reference zero cut. The forward and inverse
height readings give the true angular recut in the very same quotient.
The radial coordinate and each whole physical depth layer are unchanged. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Tod4 RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => (ℝ × ℝ)
local notation "PC" => 𝓘(ℝ,E)
local notation "K" => RModel.prod PC
variable {Q C : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
  [TopologicalSpace C] [ChartedSpace E C]

theorem the_actual_graph_alpha_recut_produces_the_two_smooth_directions_of_its_own_depth_preserving_physical_collar
    (k : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ) (kt : k.target=Ioi b×ˢ(univ:Set C))
    (kf : ContMDiffOn CutModel K ∞ k k.source) (ki : ContMDiffOn K CutModel ∞ k.symm k.target)
    (P : ℝ→C→C) (Φ : C×ℝ→C)
    (Psm : ContMDiff K PC ∞ (fun z:ℝ×C=>P z.1 z.2))
    (Φsm : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (Pzero : ∀y,P 0 y=y) (Padd : ∀s t y,P (s+t) y=P s (P t y))
    (Φzero : ∀y,Φ (y,0)=y) (Φadd : ∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (f u : ℝ×C→ℝ) :
    let B : Set (ℝ×C) := Ioi b×ˢuniv
    let A := fun z:ℝ×C => (z.1,Φ (P (f z) z.2,Real.exp (-z.1)*f z))
    let R := fun z:ℝ×C => (z.1,P (-u z) (Φ (z.2,-(Real.exp (-z.1)*u z))))
    ContMDiffOn K RModel ∞ f B → ContMDiffOn K RModel ∞ u B →
    EqOn (u ∘ A) f B → EqOn (f ∘ R) u B →
    ∃ l : OpenPartialHomeomorph Q (ℝ×C),
      l.source=k.source ∧ l.target=k.target ∧
      ContMDiffOn CutModel K ∞ l l.source ∧ ContMDiffOn K CutModel ∞ l.symm l.target ∧
      (∀q∈l.source,l q=A (k q) ∧ (l q).1=(k q).1) ∧
      (∀z∈l.target,l.symm z=k.symm (R z)) ∧
      ∀W:Set ℝ,W⊆Ioi b→l.symm '' (W×ˢ(univ:Set C))=k.symm '' (W×ˢ(univ:Set C)) := by
  intro B A R fs us uf fu
  have aMap : MapsTo A B B := fun _ h=>⟨h.1,mem_univ _⟩
  have rMap : MapsTo R B B := fun _ h=>⟨h.1,mem_univ _⟩
  have left : LeftInvOn R A B := by
    intro z hz
    have h : u (A z)=f z := uf hz
    apply Prod.ext
    · rfl
    · change P (-u (A z)) (Φ ((A z).2,-(Real.exp (-(A z).1)*u (A z))))=z.2
      rw [h]
      change P (-f z) (Φ (Φ (P (f z) z.2,Real.exp (-z.1)*f z),-(Real.exp (-z.1)*f z)))=z.2
      rw [←Φadd,add_neg_cancel,Φzero,←Padd,neg_add_cancel,Pzero]
  have right : RightInvOn R A B := by
    intro z hz
    have h : f (R z)=u z := fu hz
    apply Prod.ext
    · rfl
    · change Φ (P (f (R z)) (R z).2,Real.exp (-(R z).1)*f (R z))=z.2
      rw [h]
      change Φ (P (u z) (P (-u z) (Φ (z.2,-(Real.exp (-z.1)*u z)))),Real.exp (-z.1)*u z)=z.2
      rw [←Padd,add_neg_cancel,Pzero,←Φadd,neg_add_cancel,Φzero]
  have fst : ContMDiff K RModel ∞ (Prod.fst:ℝ×C→ℝ) := contMDiff_fst
  have snd : ContMDiff K PC ∞ (Prod.snd:ℝ×C→C) := contMDiff_snd
  have exp : ContMDiff RModel RModel ∞ (fun z:ℝ=>Real.exp (-z)) :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp contDiff_id.neg)
  have rsm : ContMDiffOn K RModel ∞ (fun z:ℝ×C=>Real.exp (-z.1)) B :=
    exp.comp_contMDiffOn fst.contMDiffOn
  have AS : ContMDiffOn K K ∞ A B := by
    have ps : ContMDiffOn K PC ∞ (fun z:ℝ×C=>P (f z) z.2) B :=
      Psm.comp_contMDiffOn (fs.prodMk snd.contMDiffOn)
    have Φs : ContMDiffOn K PC ∞ (fun z:ℝ×C=>Φ (P (f z) z.2,Real.exp (-z.1)*f z)) B :=
      Φsm.comp_contMDiffOn (ps.prodMk (rsm.mul fs))
    exact fst.contMDiffOn.prodMk Φs
  have RS : ContMDiffOn K K ∞ R B := by
    have Φs : ContMDiffOn K PC ∞ (fun z:ℝ×C=>Φ (z.2,-(Real.exp (-z.1)*u z))) B :=
      Φsm.comp_contMDiffOn (snd.contMDiffOn.prodMk (rsm.mul us).neg)
    have ps : ContMDiffOn K PC ∞ (fun z:ℝ×C=>P (-u z) (Φ (z.2,-(Real.exp (-z.1)*u z)))) B :=
      Psm.comp_contMDiffOn (us.neg.prodMk Φs)
    exact fst.contMDiffOn.prodMk ps
  let c : OpenPartialHomeomorph (ℝ×C) (ℝ×C) :=
    {toFun:=A,invFun:=R,source:=B,target:=B,map_source':=aMap,map_target':=rMap,
     left_inv':=left,right_inv':=right,open_source:=isOpen_Ioi.prod isOpen_univ,
     open_target:=isOpen_Ioi.prod isOpen_univ,continuousOn_toFun:=AS.continuousOn,
     continuousOn_invFun:=RS.continuousOn}
  let l := k.trans c
  have kin {q : Q} (h : q∈k.source) : k q∈B := by
    change k q∈Ioi b×ˢ(univ:Set C)
    rw [←kt]
    exact k.map_source h
  have Btarget : B=k.target := kt.symm
  have lS : l.source=k.source := by
    change k.source ∩ k ⁻¹' B=k.source
    exact inter_eq_self_of_subset_left (fun q h=>kin h)
  have lT : l.target=k.target := by
    change B∩R ⁻¹' k.target=k.target
    rw [←Btarget]
    exact inter_eq_self_of_subset_left (fun z hz=>rMap hz)
  have lF : ContMDiffOn CutModel K ∞ l l.source := by
    change ContMDiffOn CutModel K ∞ (A ∘ (k:Q→ℝ×C)) l.source
    rw [lS]
    exact AS.comp kf (fun q h=>kin h)
  have lI : ContMDiffOn K CutModel ∞ l.symm l.target := by
    change ContMDiffOn K CutModel ∞ ((k.symm:ℝ×C→Q) ∘ R) l.target
    rw [lT,←Btarget]
    refine ki.comp RS (fun z hz=>?_ )
    rw [←Btarget]
    exact rMap hz
  refine ⟨l,lS,lT,lF,lI,fun _ _=>⟨rfl,rfl⟩,fun _ _=>rfl,?_⟩
  intro W hw
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨R z,⟨hz.1,mem_univ _⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨A z,⟨hz.1,mem_univ _⟩,?_⟩
    change k.symm (R (A z))=k.symm z
    rw [left ⟨hw hz.1,mem_univ _⟩]
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.the_actual_graph_alpha_recut_produces_the_two_smooth_directions_of_its_own_depth_preserving_physical_collar
