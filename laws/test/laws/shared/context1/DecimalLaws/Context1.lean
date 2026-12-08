module

public import Lynx
public import Elixir.Decimal
public import DecimalLaws.Ctx4

@[expose] public section

open Lynx

set_option linter.unusedSimpArgs false

/-!
`context/1` reads the context from the process dictionary and runs `context/4`
on it without signals or a sticky bit. A value that fits the precision and
whose exponent is within the default context comes back as is
(`context1_exact`, and `context1_rep` for a representable value), and every
other finite value reaches some value (`context1_writes`), leaving a good
process dictionary either way.
-/

namespace DecimalLaws

open Elixir.Decimal

theorem context1_writes4 (d : Dispatcher) (num v : Term)
    (h : ∀ G : List String, Writes («context/4» d num .nil (.atom "false") (ctxF (atoms G))) v) :
    Writes («context/1» d num) v := by
  simp only [«context/1», «context/2», «context/3»]
  exact writes_ctx_get d _ v h

theorem context1_exact (d : Dispatcher) (s : Int) (c : Nat) (e : Int) (hn : ndig c ≤ 34) (h1 : -6176 ≤ e)
    (h2 : e + ndig c - 1 ≤ 6144) : Writes («context/1» d (dec s c e)) (dec s c e) := by
  apply context1_writes4
  intro G
  simp only [«context/4», ctx_keys_struct]
  exact ctx5_writes d s c e [] (by simp [okSigs]) (.atom "nil") (Or.inl ⟨rfl, rfl⟩) hn h1 h2 G

theorem context1_rep (d : Dispatcher) (s : Int) (c : Nat) (e : Int) (lt : c < 10 ^ 34) (lo : -6176 ≤ e)
    (hi : e ≤ 6111) : Writes («context/1» d (dec s c e)) (dec s c e) := by
  have hn := ndig_le_of_lt c 34 (by omega) lt
  exact context1_exact d s c e hn lo (by omega)

theorem context1_writes (d : Dispatcher) (s : Int) (c : Nat) (e : Int) :
    ∃ v : Term, (c < 10 ^ 34 → -6176 ≤ e → e ≤ 6111 → v = dec s c e) ∧
      Writes («context/1» d (dec s c e)) v := by
  by_cases rep : c < 10 ^ 34 ∧ -6176 ≤ e ∧ e ≤ 6111
  · exact ⟨dec s c e, fun _ _ _ => rfl, context1_rep d s c e rep.1 rep.2.1 rep.2.2⟩
  · obtain ⟨v, -, hv⟩ := ctx4_writes d s c e false
    refine ⟨v, fun a b c' => absurd ⟨a, b, c'⟩ rep, context1_writes4 d _ v fun G => ?_⟩
    simpa only [boolT_false] using hv G

end DecimalLaws
