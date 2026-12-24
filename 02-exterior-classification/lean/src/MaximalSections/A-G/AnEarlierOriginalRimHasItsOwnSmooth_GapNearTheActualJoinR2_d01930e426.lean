import C30RTod5NativeExponentialRadialChartR3

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The exact extended radial variable which reaches back to a fixed
physical rim, independently of the much later head of a particular
filling's small signed terminal chart. On the overlap the original
two physical gaps differ by one positive constant factor. -/
structure C30RTod5PhysicalLongRadialBand (φ:ℝ→ℝ)
    (p:OpenPartialHomeomorph ℝ ℝ) (b₀ b c:ℝ) where
  ψ : ℝ→ℝ
  extended : OpenPartialHomeomorph ℝ ℝ
  factor : ℝ
  positiveFactor : 0<factor
  ratio : ∀ z,φ z=factor*ψ z
  source : extended.source=Ioi b₀
  exact : ∀ z,extended z=ψ z
  antitone : StrictAnti ψ
  left : ψ b₀=1
  right : ψ c=0
  smoothInverse : ContDiffOn ℝ ∞ extended.symm extended.target
  read : ∀ d∈Ico (0:ℝ) 1,d∈extended.target ∧
    extended.symm d∈Ioc b₀ c ∧ ψ (extended.symm d)=d ∧
    (extended.symm d<c↔0<d)
  sameShort : ∀ d∈Ico (0:ℝ) 1,factor*d<1→
    b<extended.symm d ∧ factor*d∈p.target ∧ p.symm (factor*d)=extended.symm d

/-- There is no change of radius in the original metric: the two
normalizations are proportional on the entire real log line.
Only the useful source of the inverse is enlarged. -/
theorem c30rTod5_the_same_logarithmic_end_has_a_long_physical_gap_to_any_fixed_earlier_head
    (outer:Bool) (b₀ b c:ℝ) (early:b₀<b) (late:b<c)
    (φ:ℝ→ℝ) (p:OpenPartialHomeomorph ℝ ℝ) (v:ℝ)
    (one:φ b=1) (anti:StrictAnti φ) (pS:p.source=Ioi b) (pEq:∀z,p z=φ z)
    (scale:∀z,let t:ℝ:=if outer then 1 else -1
      φ z=v*(Real.exp (t*z)-Real.exp (t*c))) :
    Nonempty (C30RTod5PhysicalLongRadialBand φ p b₀ b c) := by
  classical
  let t:ℝ:=if outer then 1 else -1
  let rr:=fun z:ℝ=>Real.exp (t*z)-Real.exp (t*c)
  have sc(z:ℝ):φ z=v*rr z:=scale z
  obtain ⟨ψ,u,e,cs,as,z₀,z₁,un,rs,es,ee,ec,el,fs,fi⟩:=
    c30rTod5_real_exponential_depth_gives_a_genuine_smooth_physical_gap_chart outer b₀ c (early.trans late)
  have rrEq(z:ℝ):ψ z=u*rr z:=rs z
  let k:=v/u
  have price(z:ℝ):φ z=k*ψ z:=by
    rw [sc,rrEq]
    change v*rr z=(v/u)*(u*rr z)
    field_simp [un]
  have ps:0<ψ b:=by simpa only [z₀] using as late
  have kp:0<k:=by
    by_contra! nh
    have z: k*ψ b≤0:=mul_nonpos_of_nonpos_of_nonneg nh ps.le
    rw [←price,one] at z
    exact (not_le_of_gt zero_lt_one) z
  have dr(d:ℝ)(D:d∈Ico (0:ℝ) 1):
      d∈e.target ∧ e.symm d∈Ioc b₀ c ∧ ψ (e.symm d)=d ∧ (e.symm d<c ↔ 0<d):=by
    have range:-d∈Icc (-(ψ b₀)) (-(ψ c)):=by rw [z₁,z₀,neg_zero];exact ⟨neg_le_neg D.2.le,neg_nonpos.mpr D.1⟩
    obtain ⟨x,X,h⟩:=intermediate_value_Icc (early.trans late).le cs.neg.continuousOn range
    have f:ψ x=d:=neg_inj.mp h
    have xb:b₀<x:=X.1.lt_of_ne (fun E=>by rw [←E,z₁] at f; exact D.2.ne f.symm)
    have ex:x∈e.source:=es.symm ▸ xb
    have et:d∈e.target:=by
      have q:e x=d:=(ee x).trans f
      exact q ▸ e.map_source ex
    have a:e.symm d=x:=by rw [←f,←ee x,e.left_inv ex]
    refine ⟨et,⟨a.symm ▸ xb,a.symm ▸ X.2⟩,a.symm ▸ f,?_⟩
    rw [a]
    constructor
    · intro H
      have j:=as H
      rw [f,z₀] at j
      exact j
    · intro H
      exact X.2.lt_of_ne (fun J=>by rw [J,z₀] at f; exact H.ne' f.symm)
  refine ⟨⟨ψ,e,k,kp,price,es,ee,as,z₁,z₀,fi,dr,?_⟩⟩
  intro d D kd
  have a:φ (e.symm d)=k*d:=(price _).trans (congrArg (k*·) (dr d D).2.2.1)
  have dep:b<e.symm d:=by
    by_contra! N
    have h:=anti.antitone N
    rw [a,one] at h
    exact (not_le_of_gt kd) h
  have ep:e.symm d∈p.source:=pS.symm ▸ dep
  have eq:p (e.symm d)=k*d:=(pEq _).trans a
  exact ⟨dep,eq ▸ p.map_source ep,by rw [←eq,p.left_inv ep]⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_logarithmic_end_has_a_long_physical_gap_to_any_fixed_earlier_head
