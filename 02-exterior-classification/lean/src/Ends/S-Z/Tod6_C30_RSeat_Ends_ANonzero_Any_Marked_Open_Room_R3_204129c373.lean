import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Prod
open Set Filter Function Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Y" => ℝ×ℝ
local notation "AngularModel" => 𝓘(ℝ,ℝ×ℝ)
local notation "R" => 𝓘(ℝ,ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold AngularModel ∞ C]

/-- Construct a genuine time/angle rectangle from the given flow
itself. The transverse vector is rotated in ONE local coordinate plane
only, solely to make two independent columns; no surface orientation or
prescribed arclength geodesic is needed. Both the rectangle and its
entire transverse parameter range can be shrunk before its construction. -/
theorem a_nonzero_original_angular_velocity_constructs_an_exact_real_product_flow_rectangle_using_its_genuine_time_and_an_actual_transverse_angular_line
    (P:ℝ→C→C)(zero:∀q,P 0 q=q)(smooth:ContMDiff (ModelWithCorners.prod R AngularModel) AngularModel ∞ (fun a:ℝ×C=>P a.1 a.2))
    (p:C)(moving:deriv (fun s:ℝ=>chartAt Y p (P s p)) 0≠0)
    (V:Set C)(vo:IsOpen V)(pv:p∈V)(bmax:ℝ)(bound:0<bmax):
    let c:=chartAt Y p;let u:=deriv (fun s:ℝ=>c (P s p)) 0;let w:Y:=(-u.2,u.1)
    let ℓ:=fun t:ℝ=>c.symm (c p+t • w)
    ∃ a>0,∃ b>0,b≤bmax ∧ ∃box:OpenPartialHomeomorph Y C,
      box.source=(Ioo (-a) a)×ˢ(Ioo (-b) b) ∧ box.target⊆V ∧ p∈box.target ∧
      (∀v∈box.source,box v=P v.1 (ℓ v.2)) ∧ box (0,0)=p:=by
  classical
  intro c u w ℓ
  let F:=fun z:Y=>P z.1 (ℓ z.2)
  let f:=c∘F
  have ps:p∈c.source:=mem_chart_source Y p
  have pt:c p∈c.target:=c.map_source ps
  have lg:ℓ 0=p:=by simp [ℓ,c.left_inv ps]
  have fz:F (0,0)=p:=by simp [F,lg,zero]
  have cz:f (0,0)=c p:=congrArg c fz
  have L:ContDiff ℝ ∞ (fun t:ℝ=>c p+t • w):=contDiff_const.add (contDiff_id.smul contDiff_const)
  have line:ContMDiffAt R AngularModel ∞ ℓ 0:=by
    have at0:c p+(0:ℝ) • w=c p:=by simp
    exact (show ContMDiffAt AngularModel AngularModel ∞ c.symm (c p+(0:ℝ) • w) from at0.symm ▸ (contMDiffOn_chart_symm (I:=AngularModel) (x:=p)).contMDiffAt (c.open_target.mem_nhds pt)).comp 0 (contMDiffAt_iff_contDiffAt.mpr L.contDiffAt)
  have s1:ContMDiffAt AngularModel R ∞ (fun z:Y=>z.1) (0,0):=contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have s2:ContMDiffAt AngularModel R ∞ (fun z:Y=>z.2) (0,0):=contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have leg : ContMDiffAt AngularModel AngularModel ∞ (fun z:Y => ℓ z.2) ((0,0):Y) :=
    ContMDiffAt.comp (f:=fun z:Y=>z.2) (g:=ℓ) ((0,0):Y) line s2
  have pair : ContMDiffAt AngularModel (ModelWithCorners.prod R AngularModel) ∞ (fun z:Y => (z.1,ℓ z.2)) ((0,0):Y) := s1.prodMk leg
  have regF:ContMDiffAt AngularModel AngularModel ∞ F (0,0):=
    ContMDiffAt.comp (f:=fun z:Y => (z.1,ℓ z.2)) (g:=fun a:ℝ×C=>P a.1 a.2) ((0,0):Y) smooth.contMDiffAt pair
  have reg:ContDiffAt ℝ ∞ f (0,0):=contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt AngularModel AngularModel ∞ c (F (0,0)) from fz.symm ▸ (contMDiffOn_chart (I:=AngularModel) (x:=p)).contMDiffAt (c.open_source.mem_nhds ps)).comp (0,0) regF)
  let D:=fderiv ℝ f (0,0)
  have df:HasFDerivAt f D (0,0):=(reg.differentiableAt (by simp)).hasFDerivAt
  have first:D (1,0)=u:=by
    have along:HasDerivAt (fun s:ℝ=>(s,(0:ℝ))) (1,0) 0:=(hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
    have eqf:(f∘(fun s:ℝ=>(s,(0:ℝ))))=(fun s:ℝ=>c (P s p)):=funext (fun t=>by simp [f,F,lg])
    have ad : HasDerivAt (f∘(fun s:ℝ=>(s,(0:ℝ)))) (D (1,0)) (0:ℝ) :=
      HasFDerivAt.comp_hasDerivAt (l:=f) (l':=D) (f:=fun s:ℝ=>(s,(0:ℝ))) (f':=((1,0):Y)) (0:ℝ) df along
    have v:=ad.deriv.symm
    rw [eqf] at v
    exact v
  have second:D (0,1)=w:=by
    have along:HasDerivAt (fun s:ℝ=>((0:ℝ),s)) (0,1) 0:=(hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ))
    have good:∀ᶠ t:ℝ in 𝓝 0,c p+t • w∈c.target:=(L.continuous.continuousAt.eventually (by simpa using c.open_target.mem_nhds pt))
    have apparent:(fun t:ℝ=>c p+t • w)=ᶠ[𝓝 0] f∘(fun s:ℝ=>((0:ℝ),s)):=by
      filter_upwards [good] with t ht
      simp [f,F,ℓ,zero,c.right_inv ht]
    have lin:HasDerivAt (fun t:ℝ=>c p+t • w) w 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (c p)
    have ad : HasDerivAt (f∘(fun s:ℝ=>((0:ℝ),s))) (D (0,1)) (0:ℝ) :=
      HasFDerivAt.comp_hasDerivAt (l:=f) (l':=D) (f:=fun s:ℝ=>((0:ℝ),s)) (f':=((0,1):Y)) (0:ℝ) df along
    exact (ad.congr_of_eventuallyEq apparent).unique lin
  have det:u.1^2+u.2^2≠0:=by
    intro h;apply moving
    change u=0
    apply Prod.ext
    · change u.1=0;nlinarith [sq_nonneg u.2,sq_nonneg u.1]
    · change u.2=0;nlinarith [sq_nonneg u.1,sq_nonneg u.2]
  have ker(z:Y)(hz:D z=0):z=0:=by
    rcases z with ⟨a,b⟩
    have split:(a,b)=a • ((1,0):Y)+b • ((0,1):Y):=by ext <;> simp
    rw [split,map_add,map_smul,map_smul,first,second] at hz
    have r:a*u.1-b*u.2=0:=by have h:=congrArg Prod.fst hz;simpa [w,smul_eq_mul,sub_eq_add_neg] using h
    have s:a*u.2+b*u.1=0:=by have h:=congrArg Prod.snd hz;simpa [w,smul_eq_mul] using h
    have aa:a*(u.1^2+u.2^2)=0:=by linear_combination u.1*r+u.2*s
    have bb:b*(u.1^2+u.2^2)=0:=by linear_combination -u.2*r+u.1*s
    rw [(mul_eq_zero.mp aa).resolve_right det,(mul_eq_zero.mp bb).resolve_right det];rfl
  have inj:Injective D:=by intro a b h;apply sub_eq_zero.mp;apply ker;rw [map_sub,h,sub_self]
  have sur:Surjective D:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp inj
  let J:Y≃L[ℝ]Y:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have dJ:J.toContinuousLinearMap=D:=ContinuousLinearMap.ext (fun _=>rfl)
  have pin:HasFDerivAt f J.toContinuousLinearMap (0,0):=dJ.symm ▸ df
  let A:=reg.toOpenPartialHomeomorph f pin (by simp)
  have a0:(0,0)∈A.source:=reg.mem_toOpenPartialHomeomorph_source pin (by simp)
  let B:=A.trans c.symm
  have ae(z:Y):A z=f z:=rfl
  have bs:(0,0)∈B.source:=by
    refine ⟨a0,?_⟩
    change A ((0,0):Y) ∈ c.target
    rw [ae,cz]
    exact pt
  have B0:B (0,0)=p:=by change c.symm (f (0,0))=p;rw [cz,c.left_inv ps]
  have ne:∀ᶠ z:Y in 𝓝 (0,0),z∈B.source ∧ F z∈c.source∩V:=by
    have hV : c.source∩V ∈ 𝓝 (F (0,0)) := by
      rw [fz]
      exact (c.open_source.inter vo).mem_nhds ⟨ps,pv⟩
    filter_upwards [B.open_source.mem_nhds bs, regF.continuousAt.eventually hV] with z hz hy
    exact ⟨hz,hy⟩
  obtain ⟨N,nN,O,nO,no⟩:=mem_nhds_prod_iff.mp ne
  obtain ⟨a,apos,na⟩:=Metric.mem_nhds_iff.mp nN
  obtain ⟨d,dpos,od⟩:=Metric.mem_nhds_iff.mp nO
  let b:=min d bmax
  have bp:0<b:=lt_min dpos bound
  let W:=(Ioo (-a) a)×ˢ(Ioo (-b) b)
  have rect(z:Y)(hz:z∈W):z∈B.source ∧ F z∈c.source∩V:=by
    apply no
    constructor
    · apply na;simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hz.1
    · apply od
      have v:|z.2|<d:=(abs_lt.mpr hz.2).trans_le (min_le_left _ _)
      simpa [Metric.mem_ball,Real.dist_eq] using v
  let h:=B.restrOpen W (isOpen_Ioo.prod isOpen_Ioo)
  have at0:(0,0)∈h.source:=⟨bs,⟨neg_lt_zero.mpr apos,apos⟩,⟨neg_lt_zero.mpr bp,bp⟩⟩
  have real(z:Y)(hz:z∈h.source):h z=F z:=by
    change c.symm (c (F z))=F z
    exact c.left_inv (rect z hz.2).2.1
  have center:h (0,0)=p:=(real _ at0).trans fz
  refine ⟨a,apos,b,bp,min_le_right d bmax,h,?_,?_,center ▸ h.map_source at0,real,center⟩
  · ext z;exact ⟨fun hz=>hz.2,fun hz=>⟨(rect z hz).1,hz⟩⟩
  · intro z hz
    have src:=h.map_target hz
    have eq:=real (h.symm z) src
    rw [h.right_inv hz] at eq
    exact eq.symm ▸ (rect (h.symm z) src.2).2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_nonzero_original_angular_velocity_constructs_an_exact_real_product_flow_rectangle_using_its_genuine_time_and_an_actual_transverse_angular_line
