import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

open Set Filter Function Topology
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Y" => ℝ×ℝ
local notation "AngModel" => 𝓘(ℝ,ℝ×ℝ)
local notation "ClockModel" => 𝓘(ℝ,ℝ)

/-- In the actual angular chart no orthonormal coordinate change is needed.
The conormal to v has a one-dimensional real kernel. On that real line
a true isometry acts by a scalar with square one. -/
theorem a_linear_return_of_a_positive_actual_two_slot_form_fixing_a_nonzero_angular_vector_squares_to_the_identity
    (G:Y→L[ℝ] Y→L[ℝ]ℝ)(positive:∀v:Y,v≠0→0<G v v)
    (D:Y→L[ℝ]Y)(pair:∀v w,G (D v) (D w)=G v w)(v:Y)(vn:v≠0)(dv:D v=v):
    D.comp D=ContinuousLinearMap.id ℝ Y:=by
  let e₁:Y:=(1,0)
  let e₂:Y:=(0,1)
  let a:ℝ:=G v e₁
  let b:ℝ:=G v e₂
  have read(z:Y):G v z=z.1*a+z.2*b:=by
    have h:z=z.1 • e₁+z.2 • e₂:=by apply Prod.ext <;> simp [e₁,e₂]
    calc G v z=G v (z.1 • e₁+z.2 • e₂):=congrArg (G v) h
         _=z.1*a+z.2*b:=by simp [a,b]
  have pos:=positive v vn
  have nz:a≠0 ∨ b≠0:=by
    by_contra! h
    have q:=read v
    rw [h.1,h.2] at q
    linarith
  let w:Y:=(-b,a)
  have wn:w≠0:=by
    intro z
    have h₁: -b=0:=congrArg Prod.fst z
    have h₂:a=0:=congrArg Prod.snd z
    exact nz.elim (fun h=>h h₂) (fun h=>h (neg_eq_zero.mp h₁))
  have orth:G v w=0:=by rw [read];change -b*a+a*b=0;ring
  have kernel(z:Y)(hz:G v z=0):∃k:ℝ,z=k • w:=by
    have rel:z.1*a+z.2*b=0:=(read z).symm.trans hz
    by_cases ha:a=0
    · have hb:b≠0:=nz.resolve_left (not_not.mpr ha)
      have z₂:z.2=0:=by simpa [ha,hb] using rel
      refine ⟨-z.1/b,Prod.ext ?_ ?_⟩
      · change z.1=(-z.1/b)*(-b)
        field_simp
      · change z.2=(-z.1/b)*a
        rw [ha,z₂,mul_zero]
    · refine ⟨z.2/a,Prod.ext ?_ ?_⟩
      · change z.1=(z.2/a)*(-b)
        field_simp
        linarith only [rel]
      · change z.2=(z.2/a)*a
        field_simp
  obtain ⟨k,kw⟩:=kernel (D w) (by rw [←orth,←pair v w,dv])
  have square:k*k=1:=by
    have h:=pair w w
    rw [kw] at h
    have money:k*(k*G w w)=G w w:=by simpa [smul_eq_mul] using h
    have prod:(k*k-1)*G w w=0:=by linear_combination money
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (positive w wn).ne')
  have fixw:D (D w)=w:=by
    calc D (D w)=D (k • w):=congrArg D kw
         _=(k*k) • w:=by rw [map_smul,kw,smul_smul]
         _=w:=by rw [square,one_smul]
  apply ContinuousLinearMap.ext
  intro z
  let u:=G v z/G v v
  have uz:G v (z-u • v)=0:=by
    simp only [map_sub,map_smul,smul_eq_mul,u]
    field_simp [pos.ne'] <;> ring
  obtain ⟨q,hq⟩:=kernel _ uz
  have eq:z=q • w+u • v:=by rw [←hq,sub_add_cancel]
  change D (D z)=z
  have e01:D (D v)=v:=by rw [dv,dv]
  calc D (D z)=D (D (q • w+u • v)):=congrArg (fun x=>D (D x)) eq
       _=q • w+u • v:=by simp only [map_add,map_smul,fixw,e01]
       _=z:=eq.symm

/-- Compare the true orbit with itself after translating the original clock:
at an exact nonzero return the same original generator is fixed by the
actual differential. Its square is the differential at time T+T. -/
theorem doubling_the_positive_exact_time_of_a_real_nonzero_angular_orbit_gives_the_identity_physical_first_jet_at_that_same_mark
    {E:Type*}[TopologicalSpace E][ChartedSpace Y E][IsManifold AngModel ∞ E]
    (P:ℝ→E→E)(group:∀s t x,P (s+t) x=P s (P t x))(zero:∀x,P 0 x=x)
    (joint:ContMDiff ((ClockModel).prod AngModel) AngModel ∞ (fun a:ℝ×E=>P a.1 a.2))
    (p:E)(T:ℝ)(ret:P T p=p)
    (movement:deriv (fun s:ℝ=>chartAt Y p (P s p)) 0≠0)
    (G:Y→L[ℝ]Y→L[ℝ]ℝ)(positive:∀v:Y,v≠0→0<G v v)
    (pair:∀v w,G (mfderiv AngModel AngModel (P T) p v) (mfderiv AngModel AngModel (P T) p w)=G v w):
    P (T+T) p=p ∧ mfderiv AngModel AngModel (P (T+T)) p=ContinuousLinearMap.id ℝ Y:=by
  let f:=fun t:ℝ=>P t p
  have fp:f 0=p:=zero p
  let D:=mfderiv AngModel AngModel (P T) p
  let v:Y:=mfderiv ClockModel AngModel f 0 (1:ℝ)
  have smooth(s:ℝ):ContMDiff AngModel AngModel ∞ (P s):=joint.comp (contMDiff_const.prodMk contMDiff_id)
  have fs:ContMDiff ClockModel AngModel ∞ f:=joint.comp (contMDiff_id.prodMk contMDiff_const)
  have fm:=fs.contMDiffAt (x:=(0:ℝ)) |>.mdifferentiableAt (by simp)
  have pv:deriv (fun s:ℝ=>chartAt Y p (P s p)) 0=v:=by
    let c:=extChartAt AngModel p
    have cm:MDifferentiableAt AngModel AngModel c (f 0):=by
      rw [fp]
      exact mdifferentiableAt_extChartAt (I:=AngModel) (mem_chart_source Y p)
    have h:=congrArg (fun L:ℝ→L[ℝ]Y=>L 1) (mfderiv_comp (I:=ClockModel) (I':=AngModel) (I'':=AngModel) 0 cm fm)
    have h' : mfderiv ClockModel AngModel (c ∘ f) 0 (1:ℝ) = mfderiv ClockModel AngModel f 0 (1:ℝ) := by
      rw [fp,mfderiv_extChartAt_self] at h
      exact h
    rw [mfderiv_eq_fderiv] at h'
    change fderiv ℝ (c ∘ f) 0 1 = v at h'
    exact h'
  have ve:v≠0:=pv ▸ movement
  have comm:P T∘f=f:=funext (fun s=>by
    change P T (P s p)=P s p
    rw [←group,add_comm,group,ret])
  have d:MDifferentiableAt AngModel AngModel (P T) p:=(smooth T).contMDiffAt.mdifferentiableAt (by simp)
  have dv:D v=v:=by
    have eq:=mfderiv_comp (I:=ClockModel) (I':=AngModel) (I'':=AngModel) 0 (show MDifferentiableAt AngModel AngModel (P T) (f 0) from fp.symm ▸ d) fm
    rw [comm,fp] at eq
    exact (congrArg (fun L:ℝ→L[ℝ]Y=>L 1) eq).symm
  have sq:=a_linear_return_of_a_positive_actual_two_slot_form_fixing_a_nonzero_angular_vector_squares_to_the_identity G positive D pair v ve dv
  have pp:P (T+T)=P T∘P T:=funext (group T T)
  refine ⟨by rw [group,ret,ret],?_⟩
  rw [pp,mfderiv_comp p (ret.symm ▸ d) d,ret]
  exact sq
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.doubling_the_positive_exact_time_of_a_real_nonzero_angular_orbit_gives_the_identity_physical_first_jet_at_that_same_mark