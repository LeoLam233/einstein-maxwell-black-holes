import TOD2_REALIZATION_ACTUAL_CUT_OPEN_EMBEDDING_RESTRICT_TO_LITERAL_CLOSURE_R3

/-! A literal closed radial graph in a true ambient open collar
is an open relative chart of the same closure, on the same
side of its actual root coordinate. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]

def originalBoundedClosedRadialRoom (W:ℝ) : Opens (Ici (0:ℝ)) :=
  ⟨{x|x.val<W},isOpen_lt continuous_subtype_val continuous_const⟩

def originalRootRadialGraph (lo hi b W c a:ℝ) (hlo:lo<b) (hhi:b+W≤hi)
    (z:originalBoundedClosedRadialRoom W×S) : ℝ×Ioo lo hi×S :=
  (c+a*z.1.val.val,⟨b+z.1.val.val,
    by have Z : 0≤z.1.val.val:=z.1.val.property; linarith only [Z,hlo],
    by have Z:=z.1.property; change z.1.val.val<W at Z; linarith only [Z,hhi]⟩,z.2)

theorem original_root_radial_graph_embedding_is_open_in_exact_relative_closure
    (lo hi b W c a:ℝ) (hlo:lo<b) (hhi:b+W≤hi)
    (f:(ℝ×Ioo lo hi×S)→M) (F:IsOpenEmbedding f) (D:Set M)
    (E:∀x:(ℝ×Ioo lo hi×S),x.2.1.val<b+W→
      (f x∈D↔b≤x.2.1.val∧x.1=c+a*(x.2.1.val-b))) :
    let j:=f∘originalRootRadialGraph lo hi b W c a hlo hhi
    ∃H:∀z,j z∈D,
      IsOpenEmbedding (fun z=>(⟨j z,H z⟩:D)) := by
  intro j
  let K:=ℝ×Ioo lo hi×S
  let V:=originalBoundedClosedRadialRoom W
  let p:=originalRootRadialGraph (S:=S) lo hi b W c a hlo hhi
  let U:Set K:={x|x.2.1.val<b+W}
  have U0 : IsOpen U:=isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
  have P (z:V×S) : p z∈U:=by
    change b+z.1.val.val<b+W
    exact add_lt_add_right z.1.property b
  have HD (z:V×S) : j z∈D:=by
    apply (E (p z) (P z)).mpr
    change b≤b+z.1.val.val∧c+a*z.1.val.val=c+a*((b+z.1.val.val)-b)
    exact ⟨le_add_of_nonneg_right z.1.val.property,by rw [add_sub_cancel_left]⟩
  let r:=fun x:K=>x.2.1.val-b
  have jE : IsEmbedding j:=by
    have pC : Continuous p:=by
      have q : Continuous (fun x:V×S=>x.1.val.val):=continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)
      exact (continuous_const.add (continuous_const.mul q)).prodMk
        (((continuous_const.add q).subtype_mk _).prodMk continuous_snd)
    let q:=fun x:K=>(r x,x.2.2)
    have qC : Continuous q:=
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub continuous_const).prodMk
        (continuous_snd.comp continuous_snd))
    let z:=fun x:V×S=>(x.1.val.val,x.2)
    have Q : q∘p=z:=by funext x;change ((b+x.1.val.val)-b,x.2)=(x.1.val.val,x.2);rw [add_sub_cancel_left]
    have Z : IsEmbedding z:=(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).prodMap IsEmbedding.id
    have L : IsEmbedding (q∘p):=Q.symm ▸ Z
    exact F.isEmbedding.comp (.of_comp pC qC L)
  have R : range j=D∩f '' U:=by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨HD z,⟨p z,P z,rfl⟩⟩
    · rintro ⟨Y,⟨w,wU,rfl⟩⟩
      obtain ⟨s,Hs⟩:=(E w wU).mp Y
      have H₀ : 0≤w.2.1.val-b:=sub_nonneg.mpr s
      have Q₀ : w.2.1.val<b+W:=wU
      have H₁ : w.2.1.val-b<W:=by linarith only [Q₀]
      let z:V×S:=(⟨⟨w.2.1.val-b,H₀⟩,H₁⟩,w.2.2)
      have J : p z=w:=by
        apply Prod.ext
        · exact Hs.symm
        · apply Prod.ext
          · apply Subtype.ext
            change b+(w.2.1.val-b)=w.2.1.val
            ring
          · rfl
      exact ⟨z,congrArg f J⟩
  exact ⟨HD,original_actual_open_embedding_of_exact_relative_open_image j jE D HD
    (f '' U) (F.isOpenMap U U0) R⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_root_radial_graph_embedding_is_open_in_exact_relative_closure
