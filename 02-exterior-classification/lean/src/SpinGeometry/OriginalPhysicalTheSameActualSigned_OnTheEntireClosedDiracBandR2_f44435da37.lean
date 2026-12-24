import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! A change of unit in the *same* physical finite collar. The inward
writer remains on the same normal line and angular point. The normalized
clock reads every value in the entire closed weak Dirac band, without
changing the unbounded cylindrical end depth. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Filter Topology
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {X Ω E F : Type*} [TopologicalSpace X] [TopologicalSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F X] [ChartedSpace E Ω]
local notation "B" => 𝓘(ℝ,F)
local notation "R" => 𝓘(ℝ,ℝ)

theorem the_same_smooth_inward_writer_pays_the_entire_closed_Dirac_band_in_its_own_signed_physical_clock
    (s : X→ℝ) (ρ : X≃ₜ X) (U : Set X) (side : U={x|0<s x})
    (a : ℝ) (ap : 0<a) (ι : Ω×ℝ→X)
    (sm : ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) B ∞ ι ((univ : Set Ω)×ˢIoo (-a) a))
    (fix : ∀p,ρ (ι (p,0))=ι (p,0))
    (clock : ∀ p r,r∈Ioo (-a) a → s (ι (p,r))=r)
    (covers : ∀ x,s x∈Ioo (-a) a → ∃p,ι (p,s x)=x) :
    let c := a/4
    let s' : X→ℝ := fun x=>s x/c
    let ι' : Ω×ℝ→X := fun x=>ι (x.1,c*x.2)
    let W := (univ : Set Ω)×ˢIoo (-(4:ℝ)) 4
    IsOpen W ∧ (univ : Set Ω)×ˢIcc (0:ℝ) 2⊆W ∧
    ContMDiffOn ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) B ∞ ι' W ∧ U={x|0<s' x} ∧
    (∀x∈U,s' x≤2→∃p : Ω,ι' (p,s' x)=x) ∧
    (∀p,ρ (ι' (p,0))=ι' (p,0)) ∧ ∀ p r,r∈Icc (0:ℝ) 2 → s' (ι' (p,r))=r := by
  intro c s' ι' W
  have cp : 0<c := by dsimp [c]; positivity
  have cd : 4*c=a := by dsimp [c]; ring
  have linear (r) (hr : r∈Ioo (-(4:ℝ)) 4) : c*r∈Ioo (-a) a := by
    refine ⟨?_,?_⟩
    · have q : c*(-4)<c*r := mul_lt_mul_of_pos_left hr.1 cp
      simpa only [mul_neg,mul_comm c (4:ℝ),cd] using q
    · have q : c*r<c*4 := mul_lt_mul_of_pos_left hr.2 cp
      rwa [mul_comm c (4:ℝ),cd] at q
  have narrow : Icc (0:ℝ) 2⊆Ioo (-(4:ℝ)) 4 := by
    intro r hr
    exact ⟨lt_of_lt_of_le (by norm_num) hr.1,lt_of_le_of_lt hr.2 (by norm_num)⟩
  have res : ContMDiff R R ∞ (fun r : ℝ=>c*r) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)
  let dil : Ω×ℝ→Ω×ℝ := fun x=>(x.1,c*x.2)
  have dilS : ContMDiff ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) ((𝓘(ℝ,E)).prod (𝓘(ℝ,ℝ))) ∞ dil :=
    contMDiff_fst.prodMk (res.comp contMDiff_snd)
  refine ⟨isOpen_univ.prod isOpen_Ioo,fun x hx=>⟨mem_univ _,narrow hx.2⟩,?_,?_,?_,?_,?_⟩
  · exact sm.comp dilS.contMDiffOn (fun _ hx=>⟨mem_univ _,linear _ hx.2⟩)
  · rw [side]
    ext x
    exact (div_pos_iff_of_pos_right cp).symm
  · intro x hx hb
    have sx : 0<s x := by rwa [side] at hx
    have h' : s' x∈Ioo (-(4:ℝ)) 4 :=
      ⟨lt_trans (by norm_num) (div_pos sx cp),lt_of_le_of_lt hb (by norm_num)⟩
    have eql : c*s' x=s x := by
      dsimp [s']; field_simp
    obtain ⟨p,hp⟩ := covers x (eql ▸ linear _ h')
    refine ⟨p,?_⟩
    change ι (p,c*s' x)=x
    rwa [eql]
  · intro p
    change ρ (ι (p,c*0))=ι (p,c*0)
    simpa only [mul_zero] using fix p
  · intro p r hr
    change s (ι (p,c*r))/c=r
    rw [clock _ _ (linear _ (narrow hr)),mul_div_cancel_left₀ _ cp.ne']

#print axioms the_same_smooth_inward_writer_pays_the_entire_closed_Dirac_band_in_its_own_signed_physical_clock
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
