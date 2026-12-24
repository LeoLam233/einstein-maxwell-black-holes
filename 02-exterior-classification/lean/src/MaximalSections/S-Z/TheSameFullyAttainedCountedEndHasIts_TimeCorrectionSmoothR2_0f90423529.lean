import C30RTod5TheSameBalancedMixedEndHasAnActualWholeAffineClockReadingEveryPhysicalPositiveNormalPairAndItsExactOrbitDepthR2

namespace EMClassification.Tod4
open Set Filter Function Topology WedgeEdge C30RSeatEnds ClassificationInput
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- A single continuously normalized genuine corner phase moves the
old angular mark bijectively onto the true diagonal mark. It is onto
by the original angular-flow intermediate value argument and is
one-to-one by the already proved single counted orbit over one
genuinely small radius; no differentiability of that old phase is used. -/
theorem c30rTod5_the_same_corner_recut_is_a_homeomorphism_of_its_original_angles_and_pays_every_literal_balanced_diagonal_fibre_of_its_own_orbit_log
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val][T2Space ↥c.val]
    (D:PhysicalReferenceForOneOriginalMark R c)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (b:ℝ)(bp:0<b)(ba:b<D.a)
    (target:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (read:∀s,-Real.log b<s→∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s)∧e.symm (s,y)=D.b (r,y))
    (κ:ℝ)(l:↥c.val→ℝ)(lc:Continuous l)
    (pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2))
    (G:ℝ→ℝ→↥c.val→M)
    (orbit:∀(r:↥(Ioo (0:ℝ) D.a))(y:↥c.val),∃p:H.actualOutsideOpen,
      D.b (r,y)=H.actualOrbitProjection p ∧ ∀s:ℝ,
        G (r.val*Real.exp (κ*s)) (r.val*Real.exp (-(κ*s))) (D.P.eval (s-l y/κ) y)
          =H.flow.eval (s-l y/κ) p.val) :
    ∃ A:↥c.val≃ₜ↥c.val,(∀y,A y=D.P.eval (-(l y/κ)) y) ∧
    ∃ k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val),
      k.source=e.source ∧ k.target=e.target ∧
      (∀q,(k q).1=(e q).1 ∧ (k q).2=A (e q).2) ∧
      (∀s> -Real.log b,∀y:↥c.val,
        let p:=G (Real.exp (-s)) (Real.exp (-s)) y
        ∃h:p∈H.outside,k.symm (s,y)=H.actualOrbitProjection ⟨p,h⟩) ∧
      ∀W:Set ℝ,k.symm '' (W×ˢ(univ:Set ↥c.val))=e.symm '' (W×ˢ(univ:Set ↥c.val)) := by
  classical
  let C:=↥c.val
  let f (y:C):C:=D.P.eval (-(l y/κ)) y
  have fc:Continuous f:=pc.comp ((lc.div_const κ).neg.prodMk continuous_id)
  have cont(y:C):Continuous (fun s:ℝ=>D.P.eval s y):=
    pc.comp (continuous_id.prodMk (continuous_const : Continuous (fun _:ℝ=>y)))
  have onto:Surjective f:=c30rTod5_a_bounded_continuous_original_stationary_angular_recut_reaches_every_actual_angle
    D.P (fun y=>l y/κ) (lc.div_const κ) cont
  have old(s:ℝ)(hs:-Real.log b<s)(y:C):
      let p:=G (Real.exp (-s)) (Real.exp (-s)) (f y)
      ∃h:p∈H.outside,e.symm (s,y)=H.actualOrbitProjection ⟨p,h⟩ := by
    intro p
    obtain ⟨r,rr,Dq⟩:=read s hs y
    obtain ⟨q,Qq,flight⟩:=orbit r y
    have same:p=H.flow.eval (-(l y/κ)) q.val:=by
      have h:=flight 0
      simp only [mul_zero,neg_zero,Real.exp_zero,mul_one,zero_sub,rr] at h
      exact h
    have hp:p∈H.outside:=same.symm ▸ H.outside_stationary _ q.property
    exact ⟨hp,Dq.trans (Qq.trans (Quotient.sound ⟨-(l y/κ),same.symm⟩))⟩
  have inj:Injective f:=by
    intro y z eq
    let s:ℝ:= -Real.log b+1
    have sl:-Real.log b<s:=lt_add_one _
    obtain ⟨hy,ry⟩:=old s sl y
    obtain ⟨hz,rz⟩:=old s sl z
    have xy:H.actualOrbitProjection ⟨G (Real.exp (-s)) (Real.exp (-s)) (f y),hy⟩=
        H.actualOrbitProjection ⟨G (Real.exp (-s)) (Real.exp (-s)) (f z),hz⟩:=
      congrArg H.actualOrbitProjection (Subtype.ext (congrArg (G (Real.exp (-s)) (Real.exp (-s))) eq))
    have same:e.symm (s,y)=e.symm (s,z):=ry.trans (xy.trans rz.symm)
    have yE:(s,y)∈e.target:=by rw [target];exact ⟨sl,mem_univ _⟩
    have zE:(s,z)∈e.target:=by rw [target];exact ⟨sl,mem_univ _⟩
    exact congrArg Prod.snd (e.symm.injOn yE zE same)
  let A:C≃ₜC := Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨inj,onto⟩) fc
  let G₀:=(Homeomorph.refl ℝ).prodCongr A
  let k:=e.trans G₀.toOpenPartialHomeomorph
  have src:k.source=e.source:=by simp [k]
  have t₀:k.target=e.target:=by
    ext z
    obtain ⟨s,y⟩:=z
    change (s,y)∈(e.trans G₀.toOpenPartialHomeomorph).target↔_
    rw [OpenPartialHomeomorph.trans_target]
    change ((s,y)∈univ ∧ (s,A.symm y)∈e.target)↔(s,y)∈e.target
    rw [target]
    simp
  refine ⟨A,fun _=>rfl,k,src,t₀,fun q=>⟨rfl,rfl⟩,?_,?_⟩
  · intro s sr y p
    obtain ⟨h,read⟩:=old s sr (A.symm y)
    have phase:f (A.symm y)=y:=A.apply_symm_apply y
    have point:G (Real.exp (-s)) (Real.exp (-s)) (f (A.symm y))=p:=
      congrArg (G (Real.exp (-s)) (Real.exp (-s))) phase
    have hp:p∈H.outside:=point ▸ h
    exact ⟨hp,read.trans (congrArg H.actualOrbitProjection (Subtype.ext point))⟩
  · intro T
    have g:G₀.symm '' (T×ˢ(univ:Set C))=T×ˢ(univ:Set C):=by
      ext p
      obtain ⟨s,y⟩:=p
      constructor
      · rintro ⟨⟨v,z⟩,hz,a⟩
        rw [←a]
        exact ⟨hz.1,mem_univ _⟩
      · intro hz
        exact ⟨G₀ (s,y),⟨hz.1,mem_univ _⟩,G₀.symm_apply_apply _⟩
    change (e.symm∘G₀.symm) '' (T×ˢ(univ:Set C))=_
    calc
      _=e.symm '' (G₀.symm '' (T×ˢ(univ:Set C))):=(Set.image_image _ _ _).symm
      _=_:=by rw [g]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_corner_recut_is_a_homeomorphism_of_its_original_angles_and_pays_every_literal_balanced_diagonal_fibre_of_its_own_orbit_log
