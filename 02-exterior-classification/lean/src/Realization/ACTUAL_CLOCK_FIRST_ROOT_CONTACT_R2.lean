import TOD2_REALIZATION_ORIGINAL_GLUED_SIGNED_RADIUS_R3

/-! The actual global radius cannot change sign against the right-germ
cone rule. A first encounter is found on the original interval, so
neither global coordinate choices nor differentiability of its inverse
are needed; each encountered root is in one physical collar. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem actual_forward_nonpositive_from_root_right_germ
    (f:ℝ→ℝ) (a b:ℝ) (ab:a≤b) (Cf:ContinuousOn f (Icc a b))
    (fa:f a≤0)
    (step:∀c∈Icc a b,f c=0→
      ∃δ>0,∀t∈Icc a b,c≤t→t<c+δ→f t≤0) :
    f b≤0 := by
  by_contra! hb
  let S : Set ℝ := {t | t∈Icc a b ∧ 0<f t}
  have bS : b∈S := ⟨⟨ab,le_rfl⟩,hb⟩
  have nS : S.Nonempty := ⟨b,bS⟩
  have lS : BddBelow S := ⟨a,fun _ ht=>ht.1.1⟩
  let c:=sInf S
  have ca : a≤c := le_csInf nS (fun _ ht=>ht.1.1)
  have cb : c≤b := csInf_le lS bS
  have cD : c∈Icc a b := ⟨ca,cb⟩
  have cf : ∀ ε>0,∃δ>0,∀t∈Icc a b,dist t c<δ→dist (f t) (f c)<ε := by
    intro ε εp
    exact Metric.continuousWithinAt_iff.mp (Cf c cD) ε εp
  have cnp : f c≤0 := by
    by_contra! h
    have a' : a<c := lt_of_le_of_ne ca (fun E=> by rw [←E] at h;exact (not_lt_of_ge fa) h)
    obtain ⟨δ,dpos,D⟩ := cf (f c) h
    let d:=min (δ/2) ((c-a)/2)
    have dp:d>0 := lt_min (by linarith) (by linarith)
    have dd:d≤δ/2 := min_le_left _ _
    have da:d≤(c-a)/2 := min_le_right _ _
    have tc:c-d<c := by linarith
    have tD:c-d∈Icc a b := ⟨by linarith,le_trans tc.le cb⟩
    have tclose:dist (c-d) c<δ := by
      rw [Real.dist_eq]
      have E:c-d-c= -d := by ring
      rw [E,abs_neg,abs_of_pos dp]
      linarith
    have hf : |f (c-d)-f c|<f c := by simpa only [Real.dist_eq] using D (c-d) tD tclose
    have val := abs_lt.mp hf
    have ts:c-d∈S := ⟨tD,by linarith only [val.1]⟩
    exact (not_lt_of_ge (csInf_le lS ts)) tc
  have cn : 0≤f c := by
    by_contra! h
    obtain ⟨δ,dpos,D⟩ := cf (-f c) (by linarith)
    obtain ⟨t,tS,tt⟩ := exists_lt_of_csInf_lt nS (show sInf S<c+δ by linarith)
    have ct : c≤t := csInf_le lS tS
    have close : dist t c<δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ct)]
      linarith
    have vf : (f t-f c)< -f c :=
      (abs_lt.mp (by simpa only [Real.dist_eq] using D t tS.1 close)).2
    exact (not_lt_of_ge (show f t≤0 by linarith)) tS.2
  obtain ⟨δ,dpos,D⟩ := step c cD (le_antisymm cnp cn)
  obtain ⟨t,tS,tt⟩ := exists_lt_of_csInf_lt nS (show sInf S<c+δ by linarith)
  exact (not_lt_of_ge (D t tS.1 (csInf_le lS tS) tt)) tS.2

variable {X I:Type*} {C:I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (C i)]

/-- A true root segment is tested in its original open attachment.
The same global scalar radius certifies the assembled statement. -/
theorem original_glued_radius_preserves_nonpositive_side
    (e:∀i,OpenPartialHomeomorph (C i) X) (f:X→ℝ) (g:∀i,C i→ℝ)
    (fp:∀x,0<f x) (fc:Continuous f) (gc:∀i,Continuous (g i))
    (agrees:∀i x,x∈(e i).source→f (e i x)=g i x)
    (γ:ℝ→Space e) (a b:ℝ) (ab:a≤b) (D:ContinuousOn γ (Icc a b))
    (start:gluedOriginalScalar e f g (γ a)≤0)
    (collarStep:∀i c t,c∈Icc a b→t∈Icc a b→c≤t→
      (∀s∈Icc c t,γ s∈range (collarIncl e i))→
      gluedOriginalScalar e f g (γ c)=0→gluedOriginalScalar e f g (γ t)≤0) :
    gluedOriginalScalar e f g (γ b)≤0 := by
  let S:=gluedOriginalScalar e f g
  have SC:Continuous S := glued_original_scalar_continuous e f g fc gc agrees
  apply actual_forward_nonpositive_from_root_right_germ (S∘γ) a b ab
    (SC.comp_continuousOn D) start
  intro c hc hy
  have ex : ∃i,γ c∈range (collarIncl e i) := by
    rcases E:γ c with x|⟨i,⟨x,hx⟩⟩
    · change S (γ c)=0 at hy
      rw [E] at hy
      exact ((ne_of_gt (fp x)) hy).elim
    · exact ⟨i,x,collarIncl_beyond e i x hx⟩
  obtain ⟨i,hi⟩ := ex
  have o : IsOpen (range (collarIncl e i)) := (original_collar_openEmbedding e i).isOpen_range
  have U : γ ⁻¹' range (collarIncl e i) ∈ 𝓝[Icc a b] c := (D c hc) (o.mem_nhds hi)
  obtain ⟨δ,dpos,Dδ⟩ := Metric.mem_nhdsWithin_iff.mp U
  refine ⟨δ,dpos,fun t ht ct tt=>collarStep i c t hc ht ct ?_ hy⟩
  intro s hs
  apply Dδ
  refine ⟨?_,⟨hc.1.trans hs.1,hs.2.trans ht.2⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
  linarith only [hs.2,tt]

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_forward_nonpositive_from_root_right_germ
#print axioms EMClassification.ConverseGlue.original_glued_radius_preserves_nonpositive_side

