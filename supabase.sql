-- 跨年不打烊：帳號資料表。只有要把帳號存在 Supabase 時才需要。
-- 在 Supabase 的 SQL Editor 貼上後按 Run。可以重複執行，不會動到其他遊戲的資料。
create table if not exists public.nye_accounts (
  id       uuid primary key,
  name_key text not null unique,
  data     jsonb not null
);
-- 開啟 RLS 且不給任何政策：只有伺服器的 secret key 能讀寫，玩家的瀏覽器完全碰不到
alter table public.nye_accounts enable row level security;
revoke all on public.nye_accounts from anon, authenticated;
grant select, insert, update on public.nye_accounts to service_role;
