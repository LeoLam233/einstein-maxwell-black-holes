import TOD4_S1_ACTUAL_SHORT_VERTICAL_QUOTIENT_FROM_LOCAL_BOX_MOVES_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_ANNULAR_COLLAR

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

structure ActualS1ShortLocalFlowData {M : Type*} [TopologicalSpace M]
    (U : Set M) (φ : ℝ×M→M) (ρ : ℝ) : Prop where
  positive : 0<ρ
  zero : ∀ x∈U,φ (0,x)=x
  reverse : ∀ x∈U,∀ y∈U,∀ t∈Icc (-ρ) ρ,φ (t,x)=y→φ (-t,y)=x
  compose : ∀ x∈U,∀ y∈U,∀ z∈U,∀ t∈Icc (-ρ) ρ,∀ s∈Icc (-ρ) ρ,
    φ (t,x)=y→φ (s,y)=z→φ (t+s,x)=z
  nonreturn : ∀ x∈U,∀ y∈U,∀ t∈Icc (-(2*ρ)) (2*ρ),φ (t,x)=y→|t|<ρ
  joint : Continuous (fun p : Icc (-ρ) ρ × U=>φ (p.1.val,p.2.val))

def actualS1ShortLocalFlowSetoid
    {M : Type*} [TopologicalSpace M] (U : Set M) (φ : ℝ×M→M) (ρ : ℝ)
    (A : ActualS1ShortLocalFlowData U φ ρ) : Setoid U where
  r x y := ∃ t∈Icc (-ρ) ρ,φ (t,x.val)=y.val
  iseqv := by
    constructor
    · intro x
      exact ⟨0,⟨neg_nonpos.mpr A.positive.le,A.positive.le⟩,A.zero x.val x.property⟩
    · rintro x y ⟨t,T,H⟩
      have N : -t∈Icc (-ρ) ρ := ⟨by linarith only [T.2],by linarith only [T.1]⟩
      exact ⟨-t,N,A.reverse x.val x.property y.val y.property t T H⟩
    · rintro x y z ⟨t,T,H⟩ ⟨s,S,Q⟩
      have R : φ (t+s,x.val)=z.val :=
        A.compose x.val x.property y.val y.property z.val z.property t T s S H Q
      have L : t+s∈Icc (-(2*ρ)) (2*ρ) := ⟨by linarith only [T.1,S.1],by linarith only [T.2,S.2]⟩
      have w := abs_lt.mp (A.nonreturn x.val x.property z.val z.property _ L R)
      exact ⟨t+s,⟨w.1.le,w.2.le⟩,R⟩

/-- Hausdorffness of the original short vertical quotient uses only
the genuinely existing local clock arc, never a complete flow on
all of the ambient manifold. -/
theorem actualS1_original_short_local_flow_has_open_Hausdorff_quotient
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (U : Set M) (Uo : IsOpen U) (φ : ℝ×M→M) (ρ : ℝ)
    (A : ActualS1ShortLocalFlowData U φ ρ)
    (move : ∀ t∈Icc (-ρ) ρ,∀ a∈U,φ (t,a)∈U→
      ∃ e : OpenPartialHomeomorph M M,a∈e.source ∧ EqOn e (fun x=>φ (t,x)) e.source) :
    let S := actualS1ShortLocalFlowSetoid U φ ρ A
    let p : U→Quotient S := Quotient.mk S
    IsOpenQuotientMap p ∧ T2Space (Quotient S) := by
  dsimp only
  let S := actualS1ShortLocalFlowSetoid U φ ρ A
  let p : U→Quotient S := Quotient.mk S
  let K := Icc (-ρ) ρ
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : (U×U)×K→M := fun w=>φ (w.2.val,w.1.1.val)
  let g : (U×U)×K→M := fun w=>w.1.2.val
  have fC : Continuous f :=
    A.joint.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  have gC : Continuous g := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  let R := {w | f w=g w}
  have RC : IsClosed (Prod.fst '' R) := isClosedMap_fst_of_compactSpace _ (isClosed_eq fC gC)
  have R' : {w : U×U | p w.1=p w.2}=Prod.fst '' R := by
    ext w
    constructor
    · intro H
      obtain ⟨t,tK,F⟩ : ∃ t∈K,φ (t,w.1.val)=w.2.val := Quotient.exact H
      exact ⟨(w,⟨t,tK⟩),F,rfl⟩
    · rintro ⟨⟨x,t⟩,Q,rfl⟩
      exact Quotient.sound (show S.r x.1 x.2 from ⟨t.val,t.property,Q⟩)
  have C : IsClosed {w : U×U|p w.1=p w.2} := R'.symm ▸ RC
  have P : IsQuotientMap p := @isQuotientMap_quotient_mk' U _ S
  have OP : IsOpenQuotientMap p := by
    apply IsOpenQuotientMap.of_isOpenMap_isQuotientMap _ P
    intro B Bo
    apply P.isOpen_preimage.mp
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨a,Aa,F⟩
    obtain ⟨t,T,J⟩ : ∃ t∈Icc (-ρ) ρ,φ (t,a.val)=b.val := Quotient.exact F
    let V := (Subtype.val : U→M) '' B
    have Vo : IsOpen V := Uo.isOpenMap_subtype_val _ Bo
    obtain ⟨e,Ea,EF⟩ := move t T a.val a.property (J.symm ▸ b.property)
    have W : IsOpen (e '' (V∩e.source)) :=
      e.isOpen_image_of_subset_source (Vo.inter e.open_source) inter_subset_right
    have BW : b.val∈e '' (V∩e.source) := ⟨a.val,⟨⟨a,Aa,rfl⟩,Ea⟩,(EF Ea).trans J⟩
    have N : ∀ᶠ z in 𝓝 b,z.val∈e '' (V∩e.source) :=
      continuous_subtype_val.continuousAt.tendsto.eventually (W.eventually_mem BW)
    filter_upwards [N] with z Z
    obtain ⟨_,⟨⟨u,U',rfl⟩,Eu⟩,F⟩ := Z
    exact ⟨u,U',Quotient.sound (show S.r u z from ⟨t,T,(EF Eu).symm.trans F⟩)⟩
  exact ⟨OP,(t2Space_iff_of_isOpenQuotientMap OP).2 C⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_original_short_local_flow_has_open_Hausdorff_quotient
