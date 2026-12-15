module

public import IceEntropy.GibbsFaces
public import IceEntropy.GibbsInterior

@[expose] public section
namespace IceEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology
noncomputable section
variable {ι : Type} {U : Filter ι} {N : ι → ℕ} {f : ι → Tilt} {h a b : Tilt}

def face : Set Tilt := {x | x ∈ domain ∧ x 3 = 1}

def faceScore (h : Tilt) := ⨆ x : ↥face, entropy x.val + work h x.val

def winner (h a : Tilt) : Prop := a ∈ face ∧ entropy a + work h a = faceScore h

theorem compact_face : IsCompact face :=
  compact_domain.inter_right (isClosed_eq (continuous_apply _) continuous_const)

theorem free_bound (h : Tilt) (x : Tilt) (hx : x ∈ domain) :
    entropy x + work h x ≤ bulkP h := le_sub_iff_add_le.mp (entropy_le hx h)

theorem face_bound (h : Tilt) (ha : a ∈ face) : entropy a + work h a ≤ faceScore h := by
  refine le_ciSup (f := fun x : ↥face => entropy x.val + work h x.val) ?_ ⟨a,ha⟩
  exact ⟨bulkP h,by rintro _ ⟨x,rfl⟩; exact free_bound _ _ x.property.1⟩

theorem face_point : face.Nonempty := by
  let x : Tilt := fun i => if i = 0 ∨ i = 3 then 1 else 0
  refine ⟨x,⟨fun i => ?_,?_⟩,?_⟩
  · unfold x; split <;> norm_num
  · rw [Fin.sum_univ_four]; norm_num [x]
  · simp [x]

theorem winner_exists (h : Tilt) : ∃ a, winner h a := by
  have c : Continuous (work h) := by unfold work; fun_prop
  have u : ContinuousOn (fun x => entropy x + work h x) face :=
    (entropy_continuous.mono (show face ⊆ domain from fun _ hx => hx.1)).add c.continuousOn
  obtain ⟨x,hx,m⟩ := compact_face.exists_isMaxOn face_point u
  have := face_point.to_subtype
  refine ⟨x,hx,le_antisymm (face_bound h hx) (ciSup_le ?_)⟩
  exact fun i => m i.property

theorem winner_of_contact (hx : a ∈ contacts h) (v : a 3 = 1) :
    winner h a := by
  have := face_point.to_subtype
  refine ⟨⟨hx.1,v⟩,le_antisymm (face_bound _ ⟨hx.1,v⟩) ?_⟩
  rw [(contact_iff hx.1).mp hx]
  exact ciSup_le fun i => free_bound h _ i.property.1

theorem swap_winner (i j : Fin 4) (e : Equiv.swap i j (3 : Fin 4) = 3)
    (x : winner h a) : winner (h ∘ Equiv.swap i j) (a ∘ Equiv.swap i j) := by
  have mem {x : Tilt} (hx : x ∈ face) : x ∘ Equiv.swap i j ∈ face :=
    ⟨permute_mem _ hx.1,by simp only [Function.comp_apply,e,hx.2]⟩
  have := face_point.to_subtype
  refine ⟨mem x.1,le_antisymm (face_bound _ (mem x.1)) (ciSup_le ?_)⟩
  intro y
  have b := face_bound h (mem y.property)
  rw [swap_entropy i j x.1.1,permute_work,x.2]
  rw [swap_entropy i j y.property.1] at b
  have eq := permute_work (Equiv.swap i j) h (y.val ∘ Equiv.swap i j)
  rw [twice_swap] at eq
  rw [eq]
  exact b

def FaceUnique := ∀ h x y, winner h x → winner h y → x = y

theorem complement_contact (x : a ∈ contacts h) : 1-a ∈ contacts (-h) := by
  rw [contact_iff (complement_mem x.1),entropy_complement x.1,bulkP_neg,← (contact_iff x.1).mp x]
  simp only [work,Pi.neg_apply,Pi.sub_apply,Pi.one_apply,neg_mul,mul_sub,mul_one,
    sum_neg_distrib,sum_sub_distrib]
  ring

theorem FaceUnique.unique (f : FaceUnique) (x : a ∈ contacts h) (y : b ∈ contacts h) : a = b := by
  by_contra t
  obtain ⟨u,p,v,q,ne,i,c⟩ := contact_boundary x y t
  have eq {k x y : Tilt} (l : x ∈ contacts k) (r : y ∈ contacts k)
      (l1 : x i = 1) (r1 : y i = 1) : x = y := by
    have s := f _ _ _ (winner_of_contact (swap_contact 3 i l) (by simpa using l1))
      (winner_of_contact (swap_contact 3 i r) (by simpa using r1))
    simpa only [twice_swap] using congrArg (fun X : Tilt => X ∘ Equiv.swap 3 i) s
  apply ne
  rcases c with ⟨s,t'⟩ | ⟨s,t'⟩
  · have e := eq (complement_contact p) (complement_contact q) (by simp [s]) (by simp [t'])
    exact sub_right_injective e
  exact eq p q s t'

theorem FaceUnique.strict (f : FaceUnique) (ha : a ∈ domain) (hb : b ∈ domain)
    (ne : a ≠ b) (p : ∀ i, 0 < a i+b i ∧ a i+b i < 2) :
    (entropy a+entropy b)/2 < entropy (midpoint a b) := by
  have eq : midpoint a b = mix (1/2) (1/2) a b := by
    funext i; unfold midpoint mix; ring
  have mem : midpoint a b ∈ domain := eq.symm ▸ mix_mem ha hb (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨k,u⟩ := interior_contact mem (by
    intro i; unfold midpoint
    constructor <;> linarith only [(p i).1,(p i).2])
  have c := (contact_iff mem).mp u
  have w : work k (midpoint a b) = (work k a + work k b)/2 := by
    rw [eq,work_mix]; ring
  have l := free_bound k a ha
  have r := free_bound k b hb
  by_contra! no
  exact ne (f.unique ((contact_iff (h := k) ha).mpr (by linarith))
    ((contact_iff (h := k) hb).mpr (by linarith)))
end

end IceEntropy.PairGraph
